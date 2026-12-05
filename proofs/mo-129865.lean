import OMAStatements.S_mo_129865

/-!
# Finite orders of products of two class transpositions

The proof uses the integer-chain method of Alex Iskra (arXiv:2610.01793).
One bit records the orientation of each transposition in an alternating walk.
An eight-edge walk contains a repeated block or gives three incompatible
intersections between residue classes.
-/

namespace Proof_S_mo_129865

open Function
open OMA.S_mo_129865 (Admissible classTransposition)

structure Transposition where
  residue : Bool → ℤ
  modulus : Bool → ℤ
  residue_nonneg : ∀ b, 0 ≤ residue b
  residue_lt : ∀ b, residue b < modulus b
  disjoint : ∀ u v, residue false + modulus false * u ≠ residue true + modulus true * v

def Transposition.point (A : Transposition) (b : Bool) (t : ℤ) : ℤ :=
  A.residue b + A.modulus b * t

theorem Transposition.modulus_pos (A : Transposition) (b : Bool) : 0 < A.modulus b :=
  lt_of_le_of_lt (A.residue_nonneg b) (A.residue_lt b)

theorem Transposition.point_strictMono (A : Transposition) (b : Bool) :
    StrictMono (A.point b) := by
  intro u v huv
  exact add_lt_add_right (mul_lt_mul_of_pos_left huv (A.modulus_pos b)) _

theorem Transposition.point_ne (A : Transposition) (b : Bool) (u v : ℤ) :
    A.point b u ≠ A.point (!b) v := by
  cases b
  · exact A.disjoint u v
  · exact (A.disjoint v u).symm

theorem residue_point {r m : ℤ} (hr : 0 ≤ r) (hm : r < m) (t : ℤ) :
    (r + m * t) % m = r :=
  (Int.add_mul_emod_self_left r m t).trans (Int.emod_eq_of_lt hr hm)

theorem quotient_point {r m : ℤ} (hr : 0 ≤ r) (hm : r < m) (t : ℤ) :
    (r + m * t) / m = t := by
  rw [Int.add_mul_ediv_left _ _ (lt_of_le_of_lt hr hm).ne', Int.ediv_eq_zero_of_lt hr hm, zero_add]

def Transposition.ofAdmissible (r m s n : ℤ) (h : Admissible r m s n) : Transposition where
  residue b := if b then s else r
  modulus b := if b then n else m
  residue_nonneg b := by cases b; exacts [h.1, h.2.2.1]
  residue_lt b := by cases b; exacts [h.2.1, h.2.2.2.1]
  disjoint u v e := by
    change r + m * u = s + n * v at e
    exact h.2.2.2.2 _ ⟨residue_point h.1 h.2.1 u, e ▸ residue_point h.2.2.1 h.2.2.2.1 v⟩

def Transposition.act (A : Transposition) : ℤ → ℤ :=
  classTransposition (A.residue false) (A.modulus false) (A.residue true) (A.modulus true)

theorem Transposition.point_of_mod (A : Transposition) (b : Bool) {x : ℤ}
    (h : x % A.modulus b = A.residue b) : A.point b (x / A.modulus b) = x := by
  simpa only [Transposition.point, h] using Int.emod_add_mul_ediv x (A.modulus b)

theorem Transposition.act_point (A : Transposition) (b : Bool) (t : ℤ) :
    A.act (A.point b t) = A.point (!b) t := by
  cases b
  · simp [Transposition.act, classTransposition, Transposition.point,
      residue_point (A.residue_nonneg false) (A.residue_lt false),
      quotient_point (A.residue_nonneg false) (A.residue_lt false)]
  · have h : A.point true t % A.modulus false ≠ A.residue false := by
      intro hc
      exact A.point_ne false _ _ (A.point_of_mod false hc)
    simp only [Transposition.act, classTransposition, if_neg h, Bool.not_true]
    rw [show A.point true t % A.modulus true = A.residue true from
      residue_point (A.residue_nonneg true) (A.residue_lt true) t, if_pos rfl]
    rw [show A.point true t / A.modulus true = t from
      quotient_point (A.residue_nonneg true) (A.residue_lt true) t]
    rfl

theorem Transposition.fixed_or_point (A : Transposition) (x : ℤ) :
    A.act x = x ∨ ∃ b t, x = A.point b t := by
  by_cases h₀ : x % A.modulus false = A.residue false
  · exact Or.inr ⟨false, _, (A.point_of_mod false h₀).symm⟩
  by_cases h₁ : x % A.modulus true = A.residue true
  · exact Or.inr ⟨true, _, (A.point_of_mod true h₁).symm⟩
  exact Or.inl (by simp only [Transposition.act, classTransposition, if_neg h₀, if_neg h₁])

theorem Transposition.act_involutive (A : Transposition) : Involutive A.act := by
  intro x
  rcases A.fixed_or_point x with h | ⟨b, t, rfl⟩
  · rw [h, h]
  · simp only [A.act_point, Bool.not_not]

-- Modulo the gcd of the outer moduli, the middle transposition cannot
-- connect three corners of the two-by-two array of outer residue classes.
theorem Transposition.no_three_base (A B : Transposition) (a b : Bool)
    {u v w p p' q q' r s : ℤ}
    (hu₀ : B.point false u = A.point a p) (hu₁ : B.point true u = A.point b q)
    (hv₀ : B.point false v = A.point (!a) p') (hv₁ : B.point true v = A.point b q')
    (hw₀ : B.point false w = A.point a r) (hw₁ : B.point true w = A.point (!b) s) :
    False := by
  let g : ℤ := Int.gcd (A.modulus false) (A.modulus true)
  have hg (c : Bool) : g ∣ A.modulus c := by
    cases c
    · exact Int.gcd_dvd_left ..
    · exact Int.gcd_dvd_right ..
  have hbg : 0 < Int.gcd (B.modulus false) (B.modulus true) :=
    Int.gcd_pos_of_ne_zero_left _ (B.modulus_pos false).ne'
  obtain ⟨M, N, hMN, hM, hN⟩ := Int.exists_gcd_one hbg
  have change_res (c : Bool) :
      A.residue (!c) - A.residue c =
        if c then -(A.residue true - A.residue false) else A.residue true - A.residue false := by
    cases c <;> simp
  have change_dvd (c : Bool) (k : ℤ)
      (h : g ∣ k * (A.residue (!c) - A.residue c)) :
      g ∣ k * (A.residue true - A.residue false) := by
    rw [change_res] at h
    cases c
    · exact h
    · change g ∣ k * -(A.residue true - A.residue false) at h
      rwa [mul_neg, dvd_neg] at h
  have hd₀ : g ∣ N * (A.residue (!a) - A.residue a) := by
    have h : N * (A.residue (!a) - A.residue a) =
        M * (A.modulus b * (q' - q)) -
          N * (A.modulus (!a) * p' - A.modulus a * p) := by
      have e₀ : B.modulus false * (v - u) =
          A.residue (!a) - A.residue a + (A.modulus (!a) * p' - A.modulus a * p) := by
        unfold Transposition.point at hu₀ hv₀
        linarith only [hu₀, hv₀]
      have e₁ : B.modulus true * (v - u) = A.modulus b * (q' - q) := by
        unfold Transposition.point at hu₁ hv₁
        linarith only [hu₁, hv₁]
      rw [hM] at e₀
      rw [hN] at e₁
      linear_combination M * e₁ - N * e₀
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hg b) _) _)
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left (hg (!a)) _)
        (dvd_mul_of_dvd_left (hg a) _)) _)
  have hd₁ : g ∣ M * (A.residue (!b) - A.residue b) := by
    have h : M * (A.residue (!b) - A.residue b) =
        N * (A.modulus a * (r - p)) -
          M * (A.modulus (!b) * s - A.modulus b * q) := by
      have e₀ : B.modulus false * (w - u) = A.modulus a * (r - p) := by
        unfold Transposition.point at hu₀ hw₀
        linarith only [hu₀, hw₀]
      have e₁ : B.modulus true * (w - u) =
          A.residue (!b) - A.residue b + (A.modulus (!b) * s - A.modulus b * q) := by
        unfold Transposition.point at hu₁ hw₁
        linarith only [hu₁, hw₁]
      rw [hM] at e₀
      rw [hN] at e₁
      linear_combination N * e₀ - M * e₁
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hg a) _) _)
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left (hg (!b)) _)
        (dvd_mul_of_dvd_left (hg b) _)) _)
  let Δ := A.residue true - A.residue false
  have bez := Int.gcd_eq_gcd_ab M N
  rw [hMN] at bez
  have hΔ : g ∣ Δ := by
    have e : Δ = (M * Δ) * Int.gcdA M N + (N * Δ) * Int.gcdB M N := by
      linear_combination Δ * bez
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (change_dvd b M hd₁) _)
      (dvd_mul_of_dvd_left (change_dvd a N hd₀) _)
  obtain ⟨t, ht⟩ := hΔ
  apply A.disjoint (Int.gcdA (A.modulus false) (A.modulus true) * t)
    (-(Int.gcdB (A.modulus false) (A.modulus true) * t))
  have e := Int.gcd_eq_gcd_ab (A.modulus false) (A.modulus true)
  change g = _ at e
  change A.residue true - A.residue false = g * t at ht
  linear_combination -ht - t * e

def Transposition.Corner (A B : Transposition) (a b : Bool) : Prop :=
  ∃ u p q, B.point false u = A.point a p ∧ B.point true u = A.point b q

theorem Transposition.no_three (A B : Transposition) (x y z : Bool × Bool)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A.Corner B x.1 x.2) (hy : A.Corner B y.1 y.2) (hz : A.Corner B z.1 z.2) :
    False := by
  have base (a b : Bool) (ha : A.Corner B a b) (hb : A.Corner B (!a) b)
      (hc : A.Corner B a (!b)) : False := by
    obtain ⟨u, p, q, h₀, h₁⟩ := ha
    obtain ⟨v, p', q', h₂, h₃⟩ := hb
    obtain ⟨w, r, s, h₄, h₅⟩ := hc
    exact A.no_three_base B a b h₀ h₁ h₂ h₃ h₄ h₅
  obtain ⟨x₀, x₁⟩ := x
  obtain ⟨y₀, y₁⟩ := y
  obtain ⟨z₀, z₁⟩ := z
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> cases z₀ <;> cases z₁ <;>
    first | exact hxy rfl | exact hxz rfl | exact hyz rfl
          | exact base _ _ hx hy hz | exact base _ _ hx hz hy
          | exact base _ _ hy hx hz | exact base _ _ hy hz hx
          | exact base _ _ hz hx hy | exact base _ _ hz hy hx

-- Vary a solution of a chain by a homogeneous solution before adding an equation.
theorem shift_chain {p q : ℤ} {n : ℕ} {t : ℕ → ℤ}
    (ht : ∀ i < n, p * t i - q * t (i + 1) = -q) (z : ℤ) :
    ∀ i < n, p * (t i + p ^ i * q ^ (n - i) * z) -
      q * (t (i + 1) + p ^ (i + 1) * q ^ (n - (i + 1)) * z) = -q := by
  intro i hi
  have e : n - i = n - (i + 1) + 1 := by omega
  conv => lhs; rw [e, pow_succ q, pow_succ p]
  linear_combination ht i hi

theorem exists_chain {p q : ℤ} (h : IsCoprime p q) (n : ℕ) :
    ∃ t : ℕ → ℤ, ∀ i < n, p * t i - q * t (i + 1) = -q := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨a, b, hab⟩ := h.pow_left (m := n + 1)
    let z := -a * (p * t n)
    let v := 1 + b * (p * t n)
    refine ⟨fun i => if i ≤ n then t i + p ^ i * q ^ (n - i) * z else v, ?_⟩
    intro i hi
    by_cases hlt : i < n
    · simpa only [if_pos (Nat.le_of_lt hlt), if_pos (Nat.succ_le_of_lt hlt)] using shift_chain ht z i hlt
    · have e : i = n := by omega
      subst i
      dsimp only
      rw [if_pos (le_refl n), if_neg (by omega : ¬ n + 1 ≤ n), Nat.sub_self, pow_zero, mul_one]
      unfold z v
      rw [pow_succ p] at hab
      linear_combination -(p * t n) * hab

theorem fixed_of_strictMono_iterate {f : ℚ → ℚ} (hf : StrictMono f) {n : ℕ}
    (hn : 0 < n) {x : ℚ} (hx : f^[n] x = x) : f x = x := by
  rcases lt_trichotomy (f x) x with h | h | h
  · have hle (i : ℕ) : f^[i] x ≤ x := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [iterate_succ_apply']
        exact (hf.monotone ih).trans h.le
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply'] at hx
    exact (((hf.monotone (hle i)).trans_lt h).ne hx).elim
  · exact h
  · have hle (i : ℕ) : x ≤ f^[i] x := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [iterate_succ_apply']
        exact h.le.trans (hf.monotone ih)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply'] at hx
    exact ((h.trans_le (hf.monotone (hle i))).ne hx.symm).elim

theorem exists_open_chain {P Q : ℤ} (hpos : 0 < P * Q) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℕ → ℤ, (∀ i < n, P * t i - Q * t (i + 1) = -Q) ∧ t 0 ≠ t n := by
  have hP : P ≠ 0 := by
    intro e
    simp [e] at hpos
  obtain ⟨p, q, hcop, hp, hq⟩ :=
    Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left Q hP)
  let g : ℤ := Int.gcd P Q
  have hg : 0 < g := by
    dsimp [g]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left Q hP
  change P = p * g at hp
  change Q = q * g at hq
  have hpq : 0 < p * q := by
    have e : P * Q = p * q * (g * g) := by rw [hp, hq]; ring
    rw [e] at hpos
    exact pos_of_mul_pos_left hpos (mul_nonneg hg.le hg.le)
  have hq₀ : q ≠ 0 := by
    intro e
    simp [e] at hpq
  have hcop' : IsCoprime p q := by
    refine ⟨Int.gcdA p q, Int.gcdB p q, ?_⟩
    simpa [hcop, mul_comm] using (Int.gcd_eq_gcd_ab p q).symm
  let f : ℚ → ℚ := fun x => (p : ℚ) / (q : ℚ) * x + 1
  have hf : StrictMono f := by
    intro u v huv
    have hh : 0 < (p : ℚ) * (q : ℚ) := by exact_mod_cast hpq
    have hh' : 0 < (p : ℚ) / (q : ℚ) := by
      rcases (mul_pos_iff.mp hh) with ⟨a,b⟩ | ⟨a,b⟩
      · exact div_pos a b
      · exact div_pos_of_neg_of_neg a b
    exact add_lt_add_left (mul_lt_mul_of_pos_left huv hh') 1
  have fixed {t : ℕ → ℤ} (ht : ∀ i < n, p * t i - q * t (i + 1) = -q)
      (e : t 0 = t n) : t 0 = t 1 := by
    have he (i : ℕ) (hi : i < n) : f (t i : ℚ) = (t (i + 1) : ℚ) := by
      have hh : (p : ℚ) * (t i : ℚ) - (q : ℚ) * (t (i + 1) : ℚ) = -(q : ℚ) := by
        exact_mod_cast ht i hi
      unfold f
      field_simp
      linarith
    have he' (i : ℕ) (hi : i ≤ n) : f^[i] (t 0 : ℚ) = (t i : ℚ) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih (by omega), he i (by omega)]
    have hh : f^[n] (t 0 : ℚ) = (t 0 : ℚ) := by rw [he' n le_rfl, ← e]
    have hfix := fixed_of_strictMono_iterate hf hn hh
    rw [he 0 hn] at hfix
    exact_mod_cast hfix.symm
  obtain ⟨t, ht⟩ := exists_chain hcop' n
  have lift_chain (v : ℕ → ℤ) (hv : ∀ i < n, p * v i - q * v (i + 1) = -q)
      (hne : v 0 ≠ v n) :
      ∃ t : ℕ → ℤ, (∀ i < n, P * t i - Q * t (i + 1) = -Q) ∧ t 0 ≠ t n := by
    refine ⟨v, ?_, hne⟩
    intro i hi
    rw [hp, hq]
    linear_combination g * hv i hi
  by_cases h : t 0 = t n
  · let v (i : ℕ) := t i + p ^ i * q ^ (n - i) * 1
    have hv := shift_chain ht 1
    refine lift_chain v hv (fun e => ?_)
    have h₁ := fixed ht h
    have h₂ : v 0 = v 1 := fixed hv e
    dsimp [v] at h₂
    simp only [pow_zero, one_mul, pow_one, mul_one] at h₂
    have ex : n = (n - 1) + 1 := by omega
    have hpow : q ^ n = q ^ (n - 1) * q := by conv => lhs; rw [ex, pow_succ]
    have hmul : q ^ (n - 1) * (p - q) = 0 := by
      linear_combination -h₂ + h₁ + hpow
    have hpeq : p = q := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hq₀))
    have hh := ht 0 hn
    rw [← h₁, hpeq, sub_self] at hh
    exact hq₀ (by omega)
  · exact lift_chain t ht h

-- The first coordinate records which of the two transpositions acts next.
def step (A : Bool → Transposition) (x : Bool × ℤ) : Bool × ℤ :=
  (!x.1, (A x.1).act x.2)

def flip (x : Bool × ℤ) : Bool × ℤ :=
  (!x.1, x.2)

@[simp] theorem flip_flip (x : Bool × ℤ) : flip (flip x) = x := by
  cases x
  simp [flip]

@[simp] theorem step_flip_step (A : Bool → Transposition) (x : Bool × ℤ) :
    step A (flip (step A x)) = flip x := by
  rcases x with ⟨c, x⟩
  simp [step, flip, (A c).act_involutive x]

theorem step_injective (A : Bool → Transposition) : Injective (step A) := by
  intro x y h
  have h' := congrArg (fun z => flip (step A (flip z))) h
  simpa only [step_flip_step, flip_flip] using h'

def color (c : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then c else !c

@[simp] theorem color_zero (c : Bool) : color c 0 = c := rfl

theorem color_succ (c : Bool) (i : ℕ) : color c (i + 1) = !color c i := by
  unfold color
  split <;> split <;> simp_all <;> omega

theorem color_add (c : Bool) (i j : ℕ) : color c (i + j) = color (color c i) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, color_succ, color_succ, ih]

theorem color_even (c : Bool) {d : ℕ} (hd : d % 2 = 0) : color c d = c :=
  if_pos hd

def entry (A : Bool → Transposition) (c : Bool) (s : ℕ → Bool) (i : ℕ) : ℤ → ℤ :=
  (A (color c i)).point (s i)

def exitPoint (A : Bool → Transposition) (c : Bool) (s : ℕ → Bool) (i : ℕ) : ℤ → ℤ :=
  (A (color c i)).point (!s i)

def Run (A : Bool → Transposition) (c : Bool) (s : ℕ → Bool) (u : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ i, i + 1 < d → exitPoint A c s i (u i) = entry A c s (i + 1) (u (i + 1))

theorem run_step (A : Bool → Transposition) (c : Bool) (s : ℕ → Bool) (i : ℕ) (u : ℤ) :
    step A (color c i, entry A c s i u) = (color c (i + 1), exitPoint A c s i u) := by
  simp [step, entry, exitPoint, color_succ, Transposition.act_point]

theorem run_exit {A : Bool → Transposition} {c : Bool} {s : ℕ → Bool} {u : ℕ → ℤ} {d : ℕ}
    (hd : 0 < d) (h : Run A c s u d) :
    (step A)^[d] (c, entry A c s 0 (u 0)) = (color c d, exitPoint A c s (d - 1) (u (d - 1))) := by
  have hi (i : ℕ) (hlt : i < d) :
      (step A)^[i] (c, entry A c s 0 (u 0)) = (color c i, entry A c s i (u i)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), run_step, h i hlt]
  have he := congrArg (step A) (hi (d - 1) (by omega))
  rw [run_step, show d - 1 + 1 = d by omega] at he
  rw [← show (d - 1).succ = d by omega, iterate_succ_apply']
  simpa only [show (d - 1).succ = d by omega] using he

theorem run_order {A : Bool → Transposition} {c : Bool} {s : ℕ → Bool} {u v : ℕ → ℤ} {d : ℕ}
    (hu : Run A c s u d) (hv : Run A c s v d) (i : ℕ) (hi : i < d) :
    u i < v i ↔ u 0 < v 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : exitPoint A c s i (u i) < exitPoint A c s i (v i) ↔
        entry A c s (i + 1) (u (i + 1)) < entry A c s (i + 1) (v (i + 1)) := by
      rw [hu i hi, hv i hi]
    simp only [entry, exitPoint, (Transposition.point_strictMono _ _).lt_iff_lt] at he
    exact he.symm.trans (ih (by omega))

theorem Transposition.point_interpolate (A : Transposition) (b : Bool) (u v t : ℤ) :
    A.point b (u + (v - u) * t) = A.point b u + (A.point b v - A.point b u) * t := by
  unfold Transposition.point
  ring

-- Two successive copies of a block allow arbitrarily many copies by interpolating
-- between their integer parameters. Finite order then forces a return at the join.
theorem block_return {A : Bool → Transposition} {n : ℕ} (hn : 0 < n)
    (hper : (step A)^[n] = id) {c : Bool} {s : ℕ → Bool} {u v : ℕ → ℤ} {d : ℕ}
    (hd : 0 < d) (heven : d % 2 = 0) (hu : Run A c s u d) (hv : Run A c s v d)
    (hjoin : exitPoint A c s (d - 1) (u (d - 1)) = entry A c s 0 (v 0)) :
    u 0 = v 0 := by
  by_contra hne
  let p := exitPoint A c s (d - 1)
  let q := entry A c s 0
  let P := p (v (d - 1)) - p (u (d - 1))
  let Q := q (v 0) - q (u 0)
  have hp : StrictMono p := Transposition.point_strictMono _ _
  have hq : StrictMono q := Transposition.point_strictMono _ _
  have hPQ : 0 < P * Q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos (sub_pos.mpr (hp ((run_order hu hv _ (by omega)).mpr h))) (sub_pos.mpr (hq h))
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (hp ((run_order hv hu _ (by omega)).mpr h))) (sub_neg.mpr (hq h))
  obtain ⟨t, ht, htne⟩ := exists_open_chain hPQ hn
  let w (j i : ℕ) := u i + (v i - u i) * t j
  have hr (j : ℕ) : Run A c s (w j) d := by
    intro i hi
    have e₀ := hu i hi
    have e₁ := hv i hi
    unfold entry exitPoint at e₀ e₁ ⊢
    simp only [w, Transposition.point_interpolate, e₀, e₁]
  have hstep (j : ℕ) (hj : j < n) :
      (step A)^[d] (c, q (w j 0)) = (c, q (w (j + 1) 0)) := by
    change (step A)^[d] (c, entry A c s 0 (w j 0)) = _
    rw [run_exit hd (hr j), color_even c heven]
    apply congrArg (Prod.mk c)
    change p (w j (d - 1)) = q (w (j + 1) 0)
    have ep (k : ℕ) : p (w k (d - 1)) = p (u (d - 1)) + P * t k :=
      Transposition.point_interpolate _ _ _ _ _
    have eq (k : ℕ) : q (w k 0) = q (u 0) + Q * t k :=
      Transposition.point_interpolate _ _ _ _ _
    rw [ep, eq]
    change p (u (d - 1)) = q (v 0) at hjoin
    dsimp only [Q] at *
    linarith only [hjoin, ht j hj]
  have hwalk (j : ℕ) (hj : j ≤ n) :
      ((step A)^[d])^[j] (c, q (w 0 0)) = (c, q (w j 0)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih (by omega), hstep j (by omega)]
  have hf : ((step A)^[d])^[n] = id := by
    rw [← iterate_mul, Nat.mul_comm, iterate_mul, hper, iterate_id]
  have hw := hwalk n le_rfl
  rw [hf, id] at hw
  have he := hq.injective (congrArg Prod.snd hw)
  dsimp only [w] at he
  apply htne
  apply Int.eq_of_mul_eq_mul_left (sub_ne_zero.mpr (fun e => hne e.symm))
  linarith only [he]

def corners (s : ℕ → Bool) (i : ℕ) : Bool × Bool :=
  if s (i + 1) then (s (i + 2), !s i) else (!s i, s (i + 2))

def ThreeDistinct (u v w : Bool × Bool) : Prop := u ≠ v ∧ u ≠ w ∧ v ≠ w

def Pattern (s : ℕ → Bool) : Prop :=
  (∃ i : Fin 5, ∀ j : Fin 2, s (i + j) = s ((i : ℕ) + 2 + j)) ∨
  (∀ j : Fin 4, s j = s (4 + j)) ∨
  ThreeDistinct (corners s 0) (corners s 2) (corners s 4) ∨
  ThreeDistinct (corners s 1) (corners s 3) (corners s 5)

def finiteBits (w : Fin 8 → Bool) (i : ℕ) : Bool :=
  w ⟨i % 8, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_pattern : ∀ w : Fin 8 → Bool, Pattern (finiteBits w) := by
  unfold Pattern ThreeDistinct
  decide

theorem all_pattern (s : ℕ → Bool) : Pattern s := by
  have h := finite_pattern (fun i => s i)
  have eq (i : ℕ) (hi : i < 8) : finiteBits (fun j => s j) i = s i := by
    simp [finiteBits, Nat.mod_eq_of_lt hi]
  rcases h with h | h | h | h
  · obtain ⟨i, hi⟩ := h
    left
    refine ⟨i, fun j => ?_⟩
    have hj := hi j
    rw [eq _ (by omega), eq _ (by omega)] at hj
    exact hj
  · right
    left
    intro j
    have hj := h j
    rw [eq _ (by omega), eq _ (by omega)] at hj
    exact hj
  · right
    right
    left
    simpa (disch := omega) only [corners, eq] using h
  · right
    right
    right
    simpa (disch := omega) only [corners, eq] using h

theorem run_corner {A : Bool → Transposition} {c : Bool} {s : ℕ → Bool} {u : ℕ → ℤ}
    (h : Run A c s u 8) {i : ℕ} (hi : i + 2 < 8) :
    (A (color c i)).Corner (A (!color c i)) (corners s i).1 (corners s i).2 := by
  have h₀ := (h i (by omega)).symm
  have h₁ := h (i + 1) hi
  unfold entry exitPoint at h₀ h₁
  have e : color c (i + 1 + 1) = color c i := by simp only [color_succ, Bool.not_not]
  rw [color_succ] at h₀
  rw [e, color_succ c i] at h₁
  cases hs : s (i + 1)
  · exact ⟨u (i + 1), u i, u (i + 2), by simpa [corners, hs, Nat.add_assoc] using h₀,
      by simpa [corners, hs, Nat.add_assoc] using h₁⟩
  · exact ⟨u (i + 1), u (i + 2), u i, by simpa [corners, hs, Nat.add_assoc] using h₁,
      by simpa [corners, hs, Nat.add_assoc] using h₀⟩

theorem run_square {A : Bool → Transposition} {n : ℕ} (hn : 0 < n)
    (hper : (step A)^[n] = id) {c : Bool} {s : ℕ → Bool} {u : ℕ → ℤ}
    (hr : Run A c s u 8) {i d : ℕ} (hd : 0 < d) (heven : d % 2 = 0) (hbound : i + 2 * d ≤ 8)
    (hs : ∀ j < d, s (i + j) = s (i + d + j)) :
    u i = u (i + d) := by
  let c' := color c i
  let s' (j : ℕ) := s (i + j)
  let u' (j : ℕ) := u (i + j)
  let v' (j : ℕ) := u (i + d + j)
  have hca (j : ℕ) : color c (i + j) = color c' j := color_add ..
  have hcb (j : ℕ) : color c (i + d + j) = color c' j := by
    rw [color_add c (i + d), hca d, color_even c' heven]
  have h₀ : Run A c' s' u' d := by
    intro j hj
    have h := hr (i + j) (by omega)
    unfold entry exitPoint at h ⊢
    rw [Nat.add_assoc, hca j, hca (j + 1)] at h
    exact h
  have h₁ : Run A c' s' v' d := by
    intro j hj
    have h := hr (i + d + j) (by omega)
    unfold entry exitPoint at h ⊢
    rw [Nat.add_assoc (i + d), hcb j, hcb (j + 1), ← hs j (by omega), ← hs (j + 1) hj] at h
    exact h
  have h₂ : exitPoint A c' s' (d - 1) (u' (d - 1)) = entry A c' s' 0 (v' 0) := by
    have h := hr (i + (d - 1)) (by omega)
    unfold entry exitPoint at h ⊢
    rw [hca (d - 1), show i + (d - 1) + 1 = i + d by omega, hca d, color_even c' heven] at h
    simpa only [s', u', v', Nat.add_zero, color_zero, hs 0 hd] using h
  exact block_return hn hper hd heven h₀ h₁ h₂

theorem run_has_square {A : Bool → Transposition} {c : Bool} {s : ℕ → Bool} {u : ℕ → ℤ}
    (hr : Run A c s u 8) :
    ∃ i d : ℕ, 0 < d ∧ d ≤ 4 ∧ d % 2 = 0 ∧ i + 2 * d ≤ 8 ∧
      ∀ j < d, s (i + j) = s (i + d + j) := by
  rcases all_pattern s with h | h | h | h
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, 2, by decide, by decide, by decide, by omega, fun j hj => hi ⟨j, hj⟩⟩
  · exact ⟨0, 4, by decide, by decide, by decide, by decide, fun j hj => by simpa only [Nat.zero_add] using h ⟨j, hj⟩⟩
  · exact ((A c).no_three (A (!c)) _ _ _ h.1 h.2.1 h.2.2
      (run_corner hr (i := 0) (by decide)) (run_corner hr (i := 2) (by decide))
      (run_corner hr (i := 4) (by decide))).elim
  · exact ((A (!c)).no_three (A c) _ _ _ h.1 h.2.1 h.2.2
      (by simpa [color] using run_corner hr (i := 1) (by decide))
      (by simpa [color] using run_corner hr (i := 3) (by decide))
      (by simpa [color] using run_corner hr (i := 5) (by decide))).elim

theorem iterate_color (A : Bool → Transposition) (x : Bool × ℤ) (i : ℕ) :
    ((step A)^[i] x).1 = color x.1 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', color_succ, ← ih]
    rfl

theorem return_from_later (A : Bool → Transposition) (x : Bool × ℤ) (i m : ℕ)
    (h : (step A)^[m] ((step A)^[i] x) = (step A)^[i] x) :
    (step A)^[m] x = x := by
  apply (step_injective A).iterate i
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
  exact h

theorem short_return_or_stop (A : Bool → Transposition) {n : ℕ} (hn : 0 < n)
    (hper : (step A)^[n] = id) (x : Bool × ℤ) :
    (∃ i < 8, step A ((step A)^[i] x) = flip ((step A)^[i] x)) ∨
      ∃ j, 0 < j ∧ j ≤ 4 ∧ (step A)^[2 * j] x = x := by
  classical
  by_cases hstop : ∃ i < 8, step A ((step A)^[i] x) = flip ((step A)^[i] x)
  · exact Or.inl hstop
  right
  let z (i : ℕ) := (step A)^[i] x
  let c := x.1
  have hdata (i : ℕ) : ∃ b t, i < 8 → (z i).2 = (A (color c i)).point b t := by
    by_cases hi : i < 8
    · have hc : (z i).1 = color c i := iterate_color A x i
      rcases (A (z i).1).fixed_or_point (z i).2 with he | ⟨b, t, he⟩
      · exact (hstop ⟨i, hi, congrArg (Prod.mk (!(z i).1)) he⟩).elim
      · exact ⟨b, t, fun _ => hc ▸ he⟩
    · exact ⟨false, 0, fun h => (hi h).elim⟩
  choose s u hpoint using hdata
  have hz (i : ℕ) (hi : i < 8) : z i = (color c i, entry A c s i (u i)) :=
    Prod.ext (iterate_color A x i) (hpoint i hi)
  have hstep (i : ℕ) (hi : i < 8) :
      z (i + 1) = (color c (i + 1), exitPoint A c s i (u i)) := by
    change (step A)^[i + 1] x = _
    rw [iterate_succ_apply', show (step A)^[i] x = _ from hz i hi, run_step]
  have hr : Run A c s u 8 := by
    intro i hi
    exact congrArg Prod.snd ((hstep i (by omega)).symm.trans (hz (i + 1) hi))
  obtain ⟨i, d, hd, hd₄, hdₑ, hbound, hs⟩ := run_has_square hr
  have hu := run_square hn hper hr hd hdₑ hbound hs
  have hci : color c (i + d) = color c i :=
    (color_add c i d).trans (color_even _ hdₑ)
  have hsi : s i = s (i + d) := by simpa only [Nat.add_zero] using hs 0 hd
  have he : z (i + d) = z i := by
    rw [hz (i + d) (by omega), hz i (by omega), hci]
    simp only [entry, hci, ← hsi, ← hu]
  have per : (step A)^[d] ((step A)^[i] x) = (step A)^[i] x := by
    rw [← iterate_add_apply, Nat.add_comm]
    exact he
  refine ⟨d/2, by omega, by omega, ?_⟩
  rw [show 2 * (d/2) = d by omega]
  exact return_from_later A x i d per

theorem iterate_reverse (A : Bool → Transposition) (i : ℕ) (x : Bool × ℤ) :
    (step A)^[i] (flip ((step A)^[i] x)) = flip x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply, iterate_succ_apply', step_flip_step, ih]

-- A stationary move reverses the direction of the alternating walk.
-- Two stationary moves therefore bound a complete return.
theorem return_of_stops (A : Bool → Transposition) (x : Bool × ℤ) (j : ℕ)
    (h₁ : step A x = flip x)
    (h₂ : step A ((step A)^[j] (step A x)) = flip ((step A)^[j] (step A x))) :
    (step A)^[2 * (j + 1)] x = x := by
  have h := iterate_reverse A j (step A x)
  have rhs : flip (step A x) = x := by rw [h₁, flip_flip]
  rw [← h₂, rhs] at h
  calc
    (step A)^[2 * (j + 1)] x = (step A)^[j] ((step A)^[j + 1] (step A x)) := by
      rw [← iterate_succ_apply (step A) (j + 1), ← iterate_add_apply]
      congr 1
      omega
    _ = (step A)^[j] (step A ((step A)^[j] (step A x))) := by rw [iterate_succ_apply']
    _ = x := h

theorem short_period (A : Bool → Transposition) {n : ℕ} (hn : 0 < n)
    (hper : (step A)^[n] = id) (x : Bool × ℤ) :
    ∃ d, 0 < d ∧ d ≤ 8 ∧ (step A)^[2 * d] x = x := by
  rcases short_return_or_stop A hn hper x with ⟨i, _, hi⟩ | ⟨d, hd, hd', hdp⟩
  · let y := (step A)^[i] x
    rcases short_return_or_stop A hn hper (step A y) with ⟨j, hj, hj'⟩ | ⟨d, hd, hd', hdp⟩
    · exact ⟨j + 1, by omega, by omega,
        return_from_later A x i _ (return_of_stops A y j hi hj')⟩
    · have hp := return_from_later A y 1 (2 * d) hdp
      exact ⟨d, hd, by omega, return_from_later A x i _ hp⟩
  · exact ⟨d, hd, by omega, hdp⟩

theorem two_steps (A : Bool → Transposition) (c : Bool) (x : ℤ) :
    (step A)^[2] (c, x) = (c, ((A (!c)).act ∘ (A c).act) x) := by
  change step A (step A (c, x)) = _
  simp [step]

theorem even_steps (A : Bool → Transposition) (c : Bool) (x : ℤ) (n : ℕ) :
    (step A)^[2 * n] (c, x) = (c, ((A (!c)).act ∘ (A c).act)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply, ih, two_steps, iterate_succ_apply']

theorem periodic_steps (A : Bool → Transposition) {k : ℕ}
    (h : ((A true).act ∘ (A false).act)^[k] = id) :
    (step A)^[2 * k] = id := by
  have hf (x : ℤ) : (step A)^[2 * k] (false, x) = (false, x) := by
    rw [even_steps]
    exact congrArg (Prod.mk false) (congrFun h x)
  funext x
  rcases x with ⟨c, x⟩
  cases c
  · exact hf x
  · let y := (false, (A false).act x)
    have hy : step A y = (true, x) := by
      exact congrArg (Prod.mk true) ((A false).act_involutive x)
    change (step A)^[2 * k] (true, x) = (true, x)
    rw [← hy, ← iterate_succ_apply, iterate_succ_apply', hf]

theorem product_return (A : Bool → Transposition) {k : ℕ} (hk : 0 < k)
    (h : ((A true).act ∘ (A false).act)^[k] = id) :
    ((A true).act ∘ (A false).act)^[840] = id := by
  funext x
  obtain ⟨d, hd, hd', hp⟩ :=
    short_period A (by omega : 0 < 2 * k) (periodic_steps A h) (false, x)
  have hdiv : d ∣ 840 := by interval_cases d <;> decide
  obtain ⟨m, hm⟩ := hdiv
  rw [even_steps] at hp
  have hp' : IsPeriodicPt ((A true).act ∘ (A false).act) d x := congrArg Prod.snd hp
  rw [hm]
  exact hp'.mul_const m

end Proof_S_mo_129865

theorem OMA.solution : type_of% @OMA.S_mo_129865.main := by
  refine (Set.finite_Icc (1 : ℕ) 840).subset ?_
  intro k hk
  obtain ⟨hk, r₁, m₁, r₂, m₂, r₃, m₃, r₄, m₄, h₁, h₂, hp, hmin⟩ := hk
  change 1 ≤ k ∧ k ≤ 840
  refine ⟨hk, le_of_not_gt (fun hlarge => ?_)⟩
  apply hmin 840 (by decide) hlarge
  let A : Bool → Proof_S_mo_129865.Transposition := fun b =>
    if b then .ofAdmissible r₁ m₁ r₂ m₂ h₁ else .ofAdmissible r₃ m₃ r₄ m₄ h₂
  exact Proof_S_mo_129865.product_return A hk hp
