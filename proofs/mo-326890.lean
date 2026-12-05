import OMAStatements.S_mo_326890

namespace OMA326890

/-! ## Step 1: Primality certificate for `p0 = 331914313984493` -/

def p0 : ℕ := 331914313984493
def q0 : ℕ := 2242664283679
def W0 : ℤ := 82978578496123

theorem p0_gt_five : 5 < p0 := by norm_num [p0]
theorem p0_mod_four : p0 % 4 = 1 := by norm_num [p0]
theorem p0_eq_W0 : (p0 : ℤ) = 4 * W0 + 1 := by norm_num [p0, W0]

/-- Structural-recursion modular exponentiation with explicit fuel. -/
def powModFuel (N b e : ℕ) : ℕ → ℕ
  | 0 => 1 % N
  | k + 1 =>
    if e = 0 then 1 % N
    else
      let r := powModFuel N b (e / 2) k
      let sq := (r * r) % N
      if e % 2 = 0 then sq else (b * sq) % N

theorem powModFuel_spec (N b e k : ℕ) (hk : e < 2 ^ k) :
    (powModFuel N b e k : ZMod N) = (b : ZMod N) ^ e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he
    simp [powModFuel, ZMod.natCast_mod]
  | succ k ih =>
    by_cases he : e = 0
    · subst he
      simp [powModFuel, ZMod.natCast_mod]
    · have hk2 : e / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hk
        omega
      have ih' := ih (e / 2) hk2
      simp only [powModFuel, he, ↓reduceIte]
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        calc (b : ZMod N) ^ (e / 2) * (b : ZMod N) ^ (e / 2)
            = (b : ZMod N) ^ (e / 2 + e / 2) := by ring
          _ = (b : ZMod N) ^ e := by congr 1; omega
      · simp only [hmod, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        calc (b : ZMod N) * ((b : ZMod N) ^ (e / 2) * (b : ZMod N) ^ (e / 2))
            = (b : ZMod N) ^ (1 + (e / 2 + e / 2)) := by ring
          _ = (b : ZMod N) ^ e := by congr 1; omega

/-- Repeated squaring modulo `N`: computes `b ^ (2 ^ k) mod N` without branching. -/
def powSqFuel (N b : ℕ) : ℕ → ℕ
  | 0 => b % N
  | k + 1 =>
    let r := powSqFuel N b k
    (r * r) % N

theorem powSqFuel_spec (N b k : ℕ) :
    (powSqFuel N b k : ZMod N) = (b : ZMod N) ^ (2 ^ k) := by
  induction k with
  | zero => simp [powSqFuel, ZMod.natCast_mod]
  | succ k ih =>
    simp only [powSqFuel, ZMod.natCast_mod, Nat.cast_mul, ih]
    rw [← pow_add, ← two_mul, mul_comm, Nat.pow_succ]

/-- Split `b ^ e` in `ZMod N` at `2 ^ 22` so every `powModFuel` uses `<= 22` steps. -/
theorem zmod_pow_split22 (N b e : ℕ) (hhi : e / 2 ^ 22 < 2 ^ 22) :
    (b : ZMod N) ^ e =
      (powSqFuel N (powModFuel N b (e / 2 ^ 22) 22) 22 : ZMod N) *
        (powModFuel N b (e % 2 ^ 22) 22 : ZMod N) := by
  have hlo : e % 2 ^ 22 < 2 ^ 22 := Nat.mod_lt e (by positivity)
  rw [powSqFuel_spec, powModFuel_spec N b (e / 2 ^ 22) 22 hhi,
      powModFuel_spec N b (e % 2 ^ 22) 22 hlo, ← pow_mul, ← pow_add]
  congr 1
  rw [mul_comm, Nat.div_add_mod]

/-- Self-contained Pocklington primality criterion. -/
theorem pocklington {N a b : ℕ} (hN : 1 < N) (ha : 0 < a) (hsq : N < a * a)
    (hdvd : a ∣ N - 1) (hpow : (b : ZMod N) ^ (N - 1) = 1)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ a →
      ∃ (v : ℕ) (s t : ℤ), (b : ZMod N) ^ ((N - 1) / r) = (v : ZMod N) ∧
        s * ((v : ℤ) - 1) + t * (N : ℤ) = 1) : N.Prime := by
  by_contra hnp
  let l := N.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hlN : l ∣ N := Nat.minFac_dvd N
  have hl_lt_N : l < N := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => by
    rw [← heq] at hnp
    exact hnp hl
  have hl_sq : l * l ≤ N := by
    have hlm : l ≤ N / l := Nat.minFac_le_div (by omega) hnp
    calc l * l ≤ l * (N / l) := Nat.mul_le_mul_left l hlm
      _ = N := Nat.mul_div_cancel' hlN
  have hl_lt_a : l < a := by nlinarith
  let f : ZMod N →+* ZMod l := ZMod.castHom hlN (ZMod l)
  let b' : ZMod l := (b : ZMod l)
  have hb'_pow : b' ^ (N - 1) = 1 := by
    have := congrArg f hpow
    simpa [f, b', map_pow, map_natCast, map_one] using this
  have : Fact l.Prime := ⟨hl⟩
  have hb'_ne : b' ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by omega)] at hb'_pow
    exact zero_ne_one hb'_pow
  let d := orderOf b'
  have hd_dvd_Nm1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hb'_pow
  have hd_dvd_lm1 : d ∣ l - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb'_ne)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
    rw [hd0, zero_dvd_iff] at hd_dvd_lm1
    have := hl.two_le
    omega
  have ha_dvd_d : a ∣ d := by
    rw [← Nat.factorization_le_iff_dvd ha.ne' hd_pos.ne']
    intro r
    by_contra hlt
    push Not at hlt
    have hr : r.Prime := by
      by_contra hnp_r
      rw [Nat.factorization_eq_zero_of_not_prime a hnp_r] at hlt
      omega
    have hra : r ∣ a := by
      by_contra hnr
      rw [Nat.factorization_eq_zero_of_not_dvd hnr] at hlt
      omega
    have hNm1_ne : N - 1 ≠ 0 := by omega
    have ha_fac : a.factorization r ≤ (N - 1).factorization r :=
      (Nat.factorization_le_iff_dvd ha.ne' hNm1_ne).mpr hdvd r
    have hdr_dvd : d * r ∣ N - 1 := by
      rw [← Nat.factorization_le_iff_dvd (mul_pos hd_pos hr.pos).ne' hNm1_ne]
      intro q
      rw [Nat.factorization_mul hd_pos.ne' hr.ne_zero, Finsupp.add_apply, hr.factorization,
          Finsupp.single_apply]
      split_ifs with hqr
      · subst hqr
        omega
      · rw [add_zero]
        exact (Nat.factorization_le_iff_dvd hd_pos.ne' hNm1_ne).mpr hd_dvd_Nm1 q
    have hd_div : d ∣ (N - 1) / r := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
    have hb'_div : b' ^ ((N - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_div
    rcases hcop r hr hra with ⟨v, s, t, hv, hbez⟩
    have hv' : (v : ZMod l) = 1 := by
      have h1 := congrArg f hv
      simp only [f, map_pow, map_natCast] at h1
      rw [← h1]
      exact hb'_div
    have hl_dvd_v : (l : ℤ) ∣ (v : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hv']
    have hl_dvd_N : (l : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hlN
    have hl_dvd_one : (l : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hl_dvd_v s) (dvd_mul_of_dvd_right hl_dvd_N t)
    have hl_le_one : l ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hl_dvd_one)
    exact hl.one_lt.not_ge hl_le_one
  have ha_le_d : a ≤ d := Nat.le_of_dvd hd_pos ha_dvd_d
  have hd_le_lm1 : d ≤ l - 1 := Nat.le_of_dvd (by have := hl.two_le; omega) hd_dvd_lm1
  omega

theorem prime_4591 : Nat.Prime 4591 := by
  refine pocklington (N := 4591) (a := 459) (b := 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · rw [← powModFuel_spec 4591 11 4590 15 (by norm_num)]
    have hpm : powModFuel 4591 11 4590 15 = 1 := rfl
    rw [hpm]; norm_num
  · intro r hr hra
    have hr_cases : r = 3 ∨ r = 17 := by
      have ha_eq : (459 : ℕ) = 3 ^ 3 * 17 := by norm_num
      rw [ha_eq] at hra
      rcases hr.dvd_mul.mp hra with h3 | h17
      · left; exact ((Nat.prime_three.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow h3)).symm
      · right; exact (((by norm_num : Nat.Prime 17).dvd_iff_eq hr.ne_one).mp h17).symm
    rcases hr_cases with rfl | rfl
    · refine ⟨4280, 103, -96, ?_, by norm_num⟩
      have hdiv : (4591 - 1) / 3 = 1530 := by norm_num
      rw [hdiv, ← powModFuel_spec 4591 11 1530 15 (by norm_num)]
      have hpm : powModFuel 4591 11 1530 15 = 4280 := rfl
      rw [hpm]
    · refine ⟨1152, -706, 177, ?_, by norm_num⟩
      have hdiv : (4591 - 1) / 17 = 270 := by norm_num
      rw [hdiv, ← powModFuel_spec 4591 11 270 15 (by norm_num)]
      have hpm : powModFuel 4591 11 270 15 = 1152 := rfl
      rw [hpm]

theorem prime_68821 : Nat.Prime 68821 := by
  refine pocklington (N := 68821) (a := 1147) (b := 14) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · rw [← powModFuel_spec 68821 14 68820 20 (by norm_num)]
    have hpm : powModFuel 68821 14 68820 20 = 1 := rfl
    rw [hpm]; norm_num
  · intro r hr hra
    have hr_cases : r = 31 ∨ r = 37 := by
      have ha_eq : (1147 : ℕ) = 31 * 37 := by norm_num
      rw [ha_eq] at hra
      rcases hr.dvd_mul.mp hra with h31 | h37
      · left; exact (((by norm_num : Nat.Prime 31).dvd_iff_eq hr.ne_one).mp h31).symm
      · right; exact (((by norm_num : Nat.Prime 37).dvd_iff_eq hr.ne_one).mp h37).symm
    rcases hr_cases with rfl | rfl
    · refine ⟨8259, 5292, -635, ?_, by norm_num⟩
      have hdiv : (68821 - 1) / 31 = 2220 := by norm_num
      rw [hdiv, ← powModFuel_spec 68821 14 2220 20 (by norm_num)]
      have hpm : powModFuel 68821 14 2220 20 = 8259 := rfl
      rw [hpm]
    · refine ⟨47685, -31332, 21709, ?_, by norm_num⟩
      have hdiv : (68821 - 1) / 37 = 1860 := by norm_num
      rw [hdiv, ← powModFuel_spec 68821 14 1860 20 (by norm_num)]
      have hpm : powModFuel 68821 14 1860 20 = 47685 := rfl
      rw [hpm]

theorem prime_q0 : Nat.Prime q0 := by
  refine pocklington (N := q0) (a := 4591 * 68821) (b := 3) (by norm_num [q0]) (by norm_num)
    (by norm_num [q0]) (by norm_num [q0]) ?_ ?_
  · rw [zmod_pow_split22 q0 3 (q0 - 1) (by norm_num [q0])]
    have h1 : powModFuel q0 3 ((q0 - 1) / 2 ^ 22) 22 = 79921099327 := rfl
    have h2 : powSqFuel q0 79921099327 22 = 1488987066201 := rfl
    have h3 : powModFuel q0 3 ((q0 - 1) % 2 ^ 22) 22 = 239373955836 := rfl
    rw [h1, h2, h3, ← Nat.cast_mul, ← ZMod.natCast_mod]
    have hm : (1488987066201 * 239373955836) % q0 = 1 := by norm_num [q0]
    rw [hm]; norm_num
  · intro r hr hra
    have hr_cases : r = 4591 ∨ r = 68821 := by
      rcases hr.dvd_mul.mp hra with h1 | h2
      · left; exact ((prime_4591.dvd_iff_eq hr.ne_one).mp h1).symm
      · right; exact ((prime_68821.dvd_iff_eq hr.ne_one).mp h2).symm
    rcases hr_cases with rfl | rfl
    · refine ⟨797294840683, 542225162366, -192767739509, ?_, by norm_num [q0]⟩
      have hdiv : (q0 - 1) / 4591 = 488491458 := by norm_num [q0]
      rw [hdiv, ← powModFuel_spec q0 3 488491458 29 (by norm_num)]
      have hpm : powModFuel q0 3 488491458 29 = 797294840683 := rfl
      rw [hpm]
    · refine ⟨577724090284, 355479670009, -91573745774, ?_, by norm_num [q0]⟩
      have hdiv : (q0 - 1) / 68821 = 32586918 := by norm_num [q0]
      rw [hdiv, ← powModFuel_spec q0 3 32586918 26 (by norm_num)]
      have hpm : powModFuel q0 3 32586918 26 = 577724090284 := rfl
      rw [hpm]

theorem p0_prime : Nat.Prime p0 := by
  refine pocklington (N := p0) (a := q0) (b := 2) (by norm_num [p0]) (by norm_num [q0])
    (by norm_num [p0, q0]) (by norm_num [p0, q0]) ?_ ?_
  · have hmul : p0 - 1 = 148 * q0 := by norm_num [p0, q0]
    rw [hmul, pow_mul]
    have h148 : ((2 : ℕ) : ZMod p0) ^ 148 = ((298431426881977 : ℕ) : ZMod p0) := by
      rw [← powModFuel_spec p0 2 148 8 (by norm_num)]
      have hpm : powModFuel p0 2 148 8 = 298431426881977 := rfl
      rw [hpm]
    change (((2 : ℕ) : ZMod p0) ^ 148) ^ q0 = 1
    rw [h148, zmod_pow_split22 p0 298431426881977 q0 (by norm_num [q0])]
    have h1 : powModFuel p0 298431426881977 (q0 / 2 ^ 22) 22 = 183444817296034 := rfl
    have h2 : powSqFuel p0 183444817296034 22 = 180745749966001 := rfl
    have h3 : powModFuel p0 298431426881977 (q0 % 2 ^ 22) 22 = 240562940204255 := rfl
    rw [h1, h2, h3, ← Nat.cast_mul, ← ZMod.natCast_mod]
    have hm : (180745749966001 * 240562940204255) % p0 = 1 := by norm_num [p0]
    rw [hm]; norm_num
  · intro r hr hra
    have hr_eq : r = q0 := ((prime_q0.dvd_iff_eq hr.ne_one).mp hra).symm
    subst hr_eq
    refine ⟨298431426881977, -143375498196859, 128912049598445, ?_, by norm_num [p0]⟩
    have hdiv : (p0 - 1) / q0 = 148 := by norm_num [p0, q0]
    rw [hdiv, ← powModFuel_spec p0 2 148 8 (by norm_num)]
    have hpm : powModFuel p0 2 148 8 = 298431426881977 := rfl
    rw [hpm]

/-! ## Step 2: Concrete ring `OK W`, 20-step certificate, and `O_K^* ≤ O_p` -/

/-- Concrete representation of `ℤ[ω]` where `ω^2 = ω + W`. -/
structure OK (W : ℤ) where
  a : ℤ
  b : ℤ

theorem OK.ext {W : ℤ} {x y : OK W} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

instance (W : ℤ) : Zero (OK W) := ⟨⟨0, 0⟩⟩
instance (W : ℤ) : One (OK W) := ⟨⟨1, 0⟩⟩
instance (W : ℤ) : Add (OK W) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance (W : ℤ) : Neg (OK W) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance (W : ℤ) : Sub (OK W) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance (W : ℤ) : Mul (OK W) :=
  ⟨fun x y => ⟨x.a * y.a + W * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] theorem OK.zero_a {W : ℤ} : (0 : OK W).a = 0 := rfl
@[simp] theorem OK.zero_b {W : ℤ} : (0 : OK W).b = 0 := rfl
@[simp] theorem OK.one_a {W : ℤ} : (1 : OK W).a = 1 := rfl
@[simp] theorem OK.one_b {W : ℤ} : (1 : OK W).b = 0 := rfl
@[simp] theorem OK.add_a {W : ℤ} (x y : OK W) : (x + y).a = x.a + y.a := rfl
@[simp] theorem OK.add_b {W : ℤ} (x y : OK W) : (x + y).b = x.b + y.b := rfl
@[simp] theorem OK.neg_a {W : ℤ} (x : OK W) : (-x).a = -x.a := rfl
@[simp] theorem OK.neg_b {W : ℤ} (x : OK W) : (-x).b = -x.b := rfl
@[simp] theorem OK.sub_a {W : ℤ} (x y : OK W) : (x - y).a = x.a - y.a := rfl
@[simp] theorem OK.sub_b {W : ℤ} (x y : OK W) : (x - y).b = x.b - y.b := rfl
@[simp] theorem OK.mul_a {W : ℤ} (x y : OK W) : (x * y).a = x.a * y.a + W * x.b * y.b := rfl
@[simp] theorem OK.mul_b {W : ℤ} (x y : OK W) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

instance (W : ℤ) : CommRing (OK W) where
  add_assoc a b c := by apply OK.ext <;> simp [add_assoc]
  zero_add a := by apply OK.ext <;> simp
  add_zero a := by apply OK.ext <;> simp
  neg_add_cancel a := by apply OK.ext <;> simp
  add_comm a b := by apply OK.ext <;> simp [add_comm]
  mul_assoc a b c := by apply OK.ext <;> simp <;> ring
  one_mul a := by apply OK.ext <;> simp
  mul_one a := by apply OK.ext <;> simp
  left_distrib a b c := by apply OK.ext <;> simp <;> ring
  right_distrib a b c := by apply OK.ext <;> simp <;> ring
  zero_mul a := by apply OK.ext <;> simp
  mul_zero a := by apply OK.ext <;> simp
  mul_comm a b := by apply OK.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by apply OK.ext <;> simp
  natCast_succ n := by apply OK.ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply OK.ext
    · change Int.negSucc n = -(n + 1 : ℤ)
      rw [Int.negSucc_eq]
    · change (0 : ℤ) = -0
      ring

@[simp] theorem OK.natCast_a {W : ℤ} (n : ℕ) : ((n : OK W)).a = n := rfl
@[simp] theorem OK.natCast_b {W : ℤ} (n : ℕ) : ((n : OK W)).b = 0 := rfl
@[simp] theorem OK.intCast_a {W : ℤ} (n : ℤ) : ((n : OK W)).a = n := rfl
@[simp] theorem OK.intCast_b {W : ℤ} (n : ℤ) : ((n : OK W)).b = 0 := rfl

def OK.conj {W : ℤ} (x : OK W) : OK W := ⟨x.a + x.b, -x.b⟩
def OK.norm {W : ℤ} (x : OK W) : ℤ := x.a ^ 2 + x.a * x.b - W * x.b ^ 2

theorem OK.mul_conj {W : ℤ} (x : OK W) : x * x.conj = ⟨x.norm, 0⟩ := by
  apply OK.ext <;> simp [OK.conj, OK.norm] <;> ring

theorem OK.norm_mul {W : ℤ} (x y : OK W) : (x * y).norm = x.norm * y.norm := by
  simp only [OK.norm, OK.mul_a, OK.mul_b]
  ring

theorem OK.norm_one {W : ℤ} : (1 : OK W).norm = 1 := by simp [OK.norm]

theorem OK.unit_norm_abs {W : ℤ} (u : (OK W)ˣ) : |u.val.norm| = 1 := by
  have h : u.val.norm * u.inv.norm = 1 := by
    rw [← OK.norm_mul, u.val_inv, OK.norm_one]
  exact abs_eq (zero_le_one' ℤ) |>.mpr (Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h⟩))

noncomputable def ωR : ℝ := (1 + Real.sqrt p0) / 2
noncomputable def toReal (x : OK W0) : ℝ := (x.a : ℝ) + (x.b : ℝ) * ωR

theorem ωR_sq : ωR ^ 2 = ωR + (W0 : ℝ) := by
  have hp : (0 : ℝ) ≤ (p0 : ℝ) := by positivity
  have hsq : Real.sqrt (p0 : ℝ) ^ 2 = (p0 : ℝ) := Real.sq_sqrt hp
  have hpW : (p0 : ℝ) = 4 * (W0 : ℝ) + 1 := by exact_mod_cast p0_eq_W0
  dsimp [ωR]
  linear_combination (hsq + hpW) / 4

@[simp] theorem toReal_zero : toReal 0 = 0 := by simp [toReal]
@[simp] theorem toReal_one : toReal 1 = 1 := by simp [toReal]
@[simp] theorem toReal_add (x y : OK W0) : toReal (x + y) = toReal x + toReal y := by
  simp only [toReal, OK.add_a, OK.add_b, Int.cast_add]; ring
@[simp] theorem toReal_neg (x : OK W0) : toReal (-x) = -toReal x := by
  simp only [toReal, OK.neg_a, OK.neg_b, Int.cast_neg]; ring
@[simp] theorem toReal_sub (x y : OK W0) : toReal (x - y) = toReal x - toReal y := by
  simp only [toReal, OK.sub_a, OK.sub_b, Int.cast_sub]; ring
@[simp] theorem toReal_intCast (n : ℤ) : toReal (n : OK W0) = (n : ℝ) := by
  simp [toReal]
@[simp] theorem toReal_mul (x y : OK W0) : toReal (x * y) = toReal x * toReal y := by
  simp only [toReal, OK.mul_a, OK.mul_b, Int.cast_add, Int.cast_mul]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * ωR_sq

theorem toReal_pow (x : OK W0) (k : ℕ) : toReal (x ^ k) = (toReal x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

theorem toReal_conj (x : OK W0) :
    toReal x.conj = (x.a : ℝ) + (x.b : ℝ) * ((1 - Real.sqrt p0) / 2) := by
  simp only [toReal, OK.conj, Int.cast_add, Int.cast_neg, ωR]
  ring

theorem toReal_mul_conj (x : OK W0) : toReal x * toReal x.conj = (x.norm : ℝ) := by
  rw [← toReal_mul, OK.mul_conj]
  simp [toReal]

theorem toReal_injective : Function.Injective toReal := by
  intro x y hxy
  have hsub : toReal (x - y) = 0 := by rw [toReal_sub, hxy, sub_self]
  set s : ℤ := 2 * (x - y).a + (x - y).b
  set t : ℤ := (x - y).b
  have hlin : (s : ℝ) = -(t : ℝ) * Real.sqrt p0 := by
    simp only [toReal, ωR, s, t, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hsub ⊢
    linarith
  have hsq : s ^ 2 = t ^ 2 * (p0 : ℤ) := by
    have hsqR : ((s ^ 2 : ℤ) : ℝ) = ((t ^ 2 * (p0 : ℤ) : ℤ) : ℝ) := by
      push_cast
      have hp : (0 : ℝ) ≤ (p0 : ℝ) := by positivity
      calc (s : ℝ) ^ 2 = (-(t : ℝ) * Real.sqrt p0) ^ 2 := by rw [hlin]
        _ = (t : ℝ) ^ 2 * (Real.sqrt p0) ^ 2 := by ring
        _ = (t : ℝ) ^ 2 * (p0 : ℝ) := by rw [Real.sq_sqrt hp]
    exact Int.cast_injective hsqR
  have ht0 : t = 0 := by
    by_contra htn
    have hnat : s.natAbs ^ 2 = t.natAbs ^ 2 * p0 := by
      have : ((s.natAbs ^ 2 : ℕ) : ℤ) = ((t.natAbs ^ 2 * p0 : ℕ) : ℤ) := by
        push_cast
        simpa [sq_abs] using hsq
      exact Int.ofNat.inj this
    have hsn : s.natAbs ≠ 0 := by
      intro hs0
      rw [hs0, zero_pow two_ne_zero] at hnat
      have hp0 : p0 ≠ 0 := p0_prime.ne_zero
      rcases mul_eq_zero.mp hnat.symm with h | h
      · exact htn (Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp h))
      · exact hp0 h
    have htn_nat : t.natAbs ≠ 0 := fun h => htn (Int.natAbs_eq_zero.mp h)
    have hfac := congrArg (fun m : ℕ => m.factorization p0) hnat
    rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 htn_nat) p0_prime.ne_zero,
        Nat.factorization_pow, p0_prime.factorization, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, smul_eq_mul] at hfac
    omega
  have hs0 : s = 0 := by
    rw [ht0, zero_pow two_ne_zero, zero_mul] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hxb : x.b = y.b := by dsimp [t] at ht0; omega
  have hxa : x.a = y.a := by dsimp [s] at hs0; omega
  exact OK.ext hxa hxb

theorem sqrt_p0_bounds :
    (182185156910 : ℝ) / 10000 < Real.sqrt p0 ∧ Real.sqrt p0 < (182185156911 : ℝ) / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num [p0]
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num [p0]

theorem ωR_bounds :
    (182185166910 : ℝ) / 20000 < ωR ∧ ωR < (182185166911 : ℝ) / 20000 := by
  have ⟨h1, h2⟩ := sqrt_p0_bounds
  dsimp [ωR]
  constructor <;> linarith

theorem gamma_bounds_pos {u v c : ℤ} {m_lo m_hi : ℤ} (hc : 0 < c) (hv : 0 ≤ v)
    (hlo : (2 : ℝ) ^ m_lo * (c : ℝ) < (u : ℝ) + (v : ℝ) * ((182185166910 : ℝ) / 20000))
    (hhi : (u : ℝ) + (v : ℝ) * ((182185166911 : ℝ) / 20000) < (2 : ℝ) ^ m_hi * (c : ℝ)) :
    (2 : ℝ) ^ m_lo < toReal ⟨u, v⟩ / (c : ℝ) ∧ toReal ⟨u, v⟩ / (c : ℝ) < (2 : ℝ) ^ m_hi := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hvR : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have ⟨hw1, hw2⟩ := ωR_bounds
  dsimp [toReal]
  constructor
  · rw [lt_div_iff₀ hcR]
    nlinarith
  · rw [div_lt_iff₀ hcR]
    nlinarith

theorem gamma_bounds_neg {u v c : ℤ} {m_lo m_hi : ℤ} (hc : 0 < c) (hv : v ≤ 0)
    (hlo : (2 : ℝ) ^ m_lo * (c : ℝ) < (u : ℝ) + (v : ℝ) * ((182185166911 : ℝ) / 20000))
    (hhi : (u : ℝ) + (v : ℝ) * ((182185166910 : ℝ) / 20000) < (2 : ℝ) ^ m_hi * (c : ℝ)) :
    (2 : ℝ) ^ m_lo < toReal ⟨u, v⟩ / (c : ℝ) ∧ toReal ⟨u, v⟩ / (c : ℝ) < (2 : ℝ) ^ m_hi := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hvR : (v : ℝ) ≤ 0 := by exact_mod_cast hv
  have ⟨hw1, hw2⟩ := ωR_bounds
  dsimp [toReal]
  constructor
  · rw [lt_div_iff₀ hcR]
    nlinarith
  · rw [div_lt_iff₀ hcR]
    nlinarith

def InI (q r : ℤ) (x : OK W0) : Prop := q ∣ (x.a - r * x.b)

theorem step_ok {x : OK W0} {q_cur r_cur a_cur b_cur : ℤ} {e_lo e_hi : ℤ}
    (hx_in : InI q_cur r_cur x) (hx_norm : |x.norm| = q_cur)
    (hx_mod : (x.a : ZMod p0) = (a_cur : ZMod p0) ∧ (x.b : ZMod p0) = (b_cur : ZMod p0))
    (hx_lo : (2 : ℝ) ^ e_lo < toReal x) (hx_hi : toReal x < (2 : ℝ) ^ e_hi)
    (q_nxt r_nxt u v c c_inv m_lo m_hi a_nxt b_nxt : ℤ)
    (hc : 0 < c)
    (hc_inv : (c * c_inv) % (p0 : ℤ) = 1)
    (hnorm_eq : |OK.norm (W := W0) ⟨u, v⟩| * q_cur ^ 2 = c ^ 2 * q_nxt)
    (hg1 : c ∣ (⟨u, v⟩ * ⟨q_cur ^ 2, 0⟩ : OK W0).a ∧
           c ∣ (⟨u, v⟩ * ⟨q_cur ^ 2, 0⟩ : OK W0).b ∧
           q_nxt ∣ ((⟨u, v⟩ * ⟨q_cur ^ 2, 0⟩ : OK W0).a / c -
             r_nxt * ((⟨u, v⟩ * ⟨q_cur ^ 2, 0⟩ : OK W0).b / c)))
    (hg2 : c ∣ (⟨u, v⟩ * ⟨q_cur * r_cur, q_cur⟩ : OK W0).a ∧
           c ∣ (⟨u, v⟩ * ⟨q_cur * r_cur, q_cur⟩ : OK W0).b ∧
           q_nxt ∣ ((⟨u, v⟩ * ⟨q_cur * r_cur, q_cur⟩ : OK W0).a / c -
             r_nxt * ((⟨u, v⟩ * ⟨q_cur * r_cur, q_cur⟩ : OK W0).b / c)))
    (hg3 : c ∣ (⟨u, v⟩ * ⟨r_cur ^ 2 + W0, 2 * r_cur + 1⟩ : OK W0).a ∧
           c ∣ (⟨u, v⟩ * ⟨r_cur ^ 2 + W0, 2 * r_cur + 1⟩ : OK W0).b ∧
           q_nxt ∣ ((⟨u, v⟩ * ⟨r_cur ^ 2 + W0, 2 * r_cur + 1⟩ : OK W0).a / c -
             r_nxt * ((⟨u, v⟩ * ⟨r_cur ^ 2 + W0, 2 * r_cur + 1⟩ : OK W0).b / c)))
    (hg_lo : (2 : ℝ) ^ m_lo < toReal ⟨u, v⟩ / (c : ℝ))
    (hg_hi : toReal ⟨u, v⟩ / (c : ℝ) < (2 : ℝ) ^ m_hi)
    (hmod_a : (c_inv * (u * (a_cur ^ 2 + W0 * b_cur ^ 2) +
        W0 * v * (2 * a_cur * b_cur + b_cur ^ 2))) % (p0 : ℤ) = a_nxt)
    (hmod_b : (c_inv * (u * (2 * a_cur * b_cur + b_cur ^ 2) +
        v * (a_cur ^ 2 + W0 * b_cur ^ 2) +
        v * (2 * a_cur * b_cur + b_cur ^ 2))) % (p0 : ℤ) = b_nxt) :
    ∃ x' : OK W0, InI q_nxt r_nxt x' ∧ |x'.norm| = q_nxt ∧
      ((x'.a : ZMod p0) = (a_nxt : ZMod p0) ∧ (x'.b : ZMod p0) = (b_nxt : ZMod p0)) ∧
      (2 : ℝ) ^ (m_lo + 2 * e_lo) < toReal x' ∧ toReal x' < (2 : ℝ) ^ (m_hi + 2 * e_hi) := by
  rcases hx_in with ⟨s, hs⟩
  have hxa : x.a = q_cur * s + r_cur * x.b := by linarith
  let g1 : OK W0 := ⟨q_cur ^ 2, 0⟩
  let g2 : OK W0 := ⟨q_cur * r_cur, q_cur⟩
  let g3 : OK W0 := ⟨r_cur ^ 2 + W0, 2 * r_cur + 1⟩
  let p1 := (⟨u, v⟩ : OK W0) * g1
  let p2 := (⟨u, v⟩ : OK W0) * g2
  let p3 := (⟨u, v⟩ : OK W0) * g3
  let prod := (⟨u, v⟩ : OK W0) * (x * x)
  have hxx : x * x = ((s ^ 2 : ℤ) : OK W0) * g1 + ((2 * s * x.b : ℤ) : OK W0) * g2 +
      ((x.b ^ 2 : ℤ) : OK W0) * g3 := by
    apply OK.ext
    · simp only [OK.mul_a, OK.add_a, OK.intCast_a, OK.intCast_b, g1, g2, g3]
      rw [hxa]; ring
    · simp only [OK.mul_b, OK.add_b, OK.intCast_a, OK.intCast_b, g1, g2, g3]
      rw [hxa]; ring
  have hprod : prod = ((s ^ 2 : ℤ) : OK W0) * p1 + ((2 * s * x.b : ℤ) : OK W0) * p2 +
      ((x.b ^ 2 : ℤ) : OK W0) * p3 := by
    dsimp [prod, p1, p2, p3]
    rw [hxx]
    ring
  have hpa : prod.a = s ^ 2 * p1.a + 2 * s * x.b * p2.a + x.b ^ 2 * p3.a := by
    rw [hprod]; simp only [OK.add_a, OK.mul_a, OK.intCast_a, OK.intCast_b]; ring
  have hpb : prod.b = s ^ 2 * p1.b + 2 * s * x.b * p2.b + x.b ^ 2 * p3.b := by
    rw [hprod]; simp only [OK.add_b, OK.mul_b, OK.intCast_a, OK.intCast_b]; ring
  rcases hg1 with ⟨⟨q1a, h1a⟩, ⟨q1b, h1b⟩, h1q⟩
  rcases hg2 with ⟨⟨q2a, h2a⟩, ⟨q2b, h2b⟩, h2q⟩
  rcases hg3 with ⟨⟨q3a, h3a⟩, ⟨q3b, h3b⟩, h3q⟩
  let x' : OK W0 := ⟨s ^ 2 * q1a + 2 * s * x.b * q2a + x.b ^ 2 * q3a,
    s ^ 2 * q1b + 2 * s * x.b * q2b + x.b ^ 2 * q3b⟩
  have hcx' : (c : OK W0) * x' = prod := by
    apply OK.ext
    · simp only [OK.mul_a, OK.intCast_a, OK.intCast_b, mul_zero, zero_mul, add_zero, x']
      rw [hpa, h1a, h2a, h3a]; ring
    · simp only [OK.mul_b, OK.intCast_a, OK.intCast_b, zero_mul, add_zero, x']
      rw [hpb, h1b, h2b, h3b]; ring
  refine ⟨x', ?_, ?_, ?_, ?_, ?_⟩
  · have hq1a : p1.a / c = q1a := by rw [h1a]; exact Int.mul_ediv_cancel_left q1a hc.ne'
    have hq1b : p1.b / c = q1b := by rw [h1b]; exact Int.mul_ediv_cancel_left q1b hc.ne'
    have hq2a : p2.a / c = q2a := by rw [h2a]; exact Int.mul_ediv_cancel_left q2a hc.ne'
    have hq2b : p2.b / c = q2b := by rw [h2b]; exact Int.mul_ediv_cancel_left q2b hc.ne'
    have hq3a : p3.a / c = q3a := by rw [h3a]; exact Int.mul_ediv_cancel_left q3a hc.ne'
    have hq3b : p3.b / c = q3b := by rw [h3b]; exact Int.mul_ediv_cancel_left q3b hc.ne'
    rw [hq1a, hq1b] at h1q; rw [hq2a, hq2b] at h2q; rw [hq3a, hq3b] at h3q
    dsimp [InI, x']
    have hlin : (s ^ 2 * q1a + 2 * s * x.b * q2a + x.b ^ 2 * q3a) -
        r_nxt * (s ^ 2 * q1b + 2 * s * x.b * q2b + x.b ^ 2 * q3b) =
        s ^ 2 * (q1a - r_nxt * q1b) + 2 * s * x.b * (q2a - r_nxt * q2b) +
        x.b ^ 2 * (q3a - r_nxt * q3b) := by ring
    rw [hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1q _) (dvd_mul_of_dvd_right h2q _))
      (dvd_mul_of_dvd_right h3q _)
  · have hnorm_cx' : |((c : OK W0) * x').norm| = c ^ 2 * |x'.norm| := by
      rw [OK.norm_mul, abs_mul]
      have hcn : (c : OK W0).norm = c ^ 2 := by simp [OK.norm]
      rw [hcn, abs_of_nonneg (sq_nonneg c)]
    have hnorm_prod : |prod.norm| = |OK.norm (W := W0) ⟨u, v⟩| * q_cur ^ 2 := by
      dsimp [prod]
      rw [OK.norm_mul, OK.norm_mul, abs_mul, abs_mul, hx_norm, sq]
    rw [hcx', hnorm_prod, hnorm_eq] at hnorm_cx'
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    exact mul_left_cancel₀ hc2 hnorm_cx'.symm
  · have hcinvZ : ((c_inv : ZMod p0) * (c : ZMod p0)) = 1 := by
      have : ((c * c_inv : ℤ) : ZMod p0) = ((1 : ℤ) : ZMod p0) := by
        rw [← ZMod.intCast_mod, hc_inv]
      push_cast at this
      linear_combination this
    have hcxa : ((c : ZMod p0) * (x'.a : ZMod p0)) = (prod.a : ZMod p0) := by
      have h := congrArg (fun z : OK W0 => (z.a : ZMod p0)) hcx'
      simpa [OK.mul_a] using h
    have hcxb : ((c : ZMod p0) * (x'.b : ZMod p0)) = (prod.b : ZMod p0) := by
      have h := congrArg (fun z : OK W0 => (z.b : ZMod p0)) hcx'
      simpa [OK.mul_b] using h
    have hpaZ : (prod.a : ZMod p0) = (u : ZMod p0) * (a_cur ^ 2 + W0 * b_cur ^ 2) +
        W0 * (v : ZMod p0) * (2 * a_cur * b_cur + b_cur ^ 2) := by
      dsimp [prod]
      simp only [Int.cast_add, Int.cast_mul]
      rw [hx_mod.1, hx_mod.2]
      ring
    have hpbZ : (prod.b : ZMod p0) = (u : ZMod p0) * (2 * a_cur * b_cur + b_cur ^ 2) +
        (v : ZMod p0) * (a_cur ^ 2 + W0 * b_cur ^ 2) +
        (v : ZMod p0) * (2 * a_cur * b_cur + b_cur ^ 2) := by
      dsimp [prod]
      simp only [Int.cast_add, Int.cast_mul]
      rw [hx_mod.1, hx_mod.2]
      ring
    constructor
    · have ha_cast : ((c_inv * (u * (a_cur ^ 2 + W0 * b_cur ^ 2) +
          W0 * v * (2 * a_cur * b_cur + b_cur ^ 2)) : ℤ) : ZMod p0) = (a_nxt : ZMod p0) := by
        rw [← ZMod.intCast_mod, hmod_a]
      push_cast at ha_cast
      calc (x'.a : ZMod p0) = ((c_inv : ZMod p0) * (c : ZMod p0)) * (x'.a : ZMod p0) := by
            rw [hcinvZ, one_mul]
        _ = (c_inv : ZMod p0) * ((c : ZMod p0) * (x'.a : ZMod p0)) := by ring
        _ = (c_inv : ZMod p0) * (prod.a : ZMod p0) := by rw [hcxa]
        _ = (a_nxt : ZMod p0) := by rw [hpaZ]; exact ha_cast
    · have hb_cast : ((c_inv * (u * (2 * a_cur * b_cur + b_cur ^ 2) +
          v * (a_cur ^ 2 + W0 * b_cur ^ 2) +
          v * (2 * a_cur * b_cur + b_cur ^ 2)) : ℤ) : ZMod p0) = (b_nxt : ZMod p0) := by
        rw [← ZMod.intCast_mod, hmod_b]
      push_cast at hb_cast
      calc (x'.b : ZMod p0) = ((c_inv : ZMod p0) * (c : ZMod p0)) * (x'.b : ZMod p0) := by
            rw [hcinvZ, one_mul]
        _ = (c_inv : ZMod p0) * ((c : ZMod p0) * (x'.b : ZMod p0)) := by ring
        _ = (c_inv : ZMod p0) * (prod.b : ZMod p0) := by rw [hcxb]
        _ = (b_nxt : ZMod p0) := by rw [hpbZ]; exact hb_cast
  · have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
    have hrx' : toReal x' = (toReal ⟨u, v⟩ / (c : ℝ)) * (toReal x) ^ 2 := by
      have h := congrArg toReal hcx'
      rw [toReal_mul, toReal_intCast] at h
      dsimp [prod] at h
      rw [toReal_mul, toReal_mul, ← sq] at h
      rw [div_mul_eq_mul_div, eq_div_iff hcR.ne']
      linarith
    have hx_pos : 0 < toReal x := lt_trans (by positivity) hx_lo
    have hx2_lo : (2 : ℝ) ^ (2 * e_lo) < (toReal x) ^ 2 := by
      rw [show (2 * e_lo : ℤ) = e_lo + e_lo by ring, zpow_add₀ (by norm_num), sq]
      exact mul_lt_mul hx_lo (le_of_lt hx_lo) (by positivity) (le_of_lt hx_pos)
    rw [hrx', zpow_add₀ (by norm_num)]
    exact mul_lt_mul hg_lo (le_of_lt hx2_lo) (by positivity) (le_of_lt (lt_trans (by positivity) hg_lo))
  · have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
    have hrx' : toReal x' = (toReal ⟨u, v⟩ / (c : ℝ)) * (toReal x) ^ 2 := by
      have h := congrArg toReal hcx'
      rw [toReal_mul, toReal_intCast] at h
      dsimp [prod] at h
      rw [toReal_mul, toReal_mul, ← sq] at h
      rw [div_mul_eq_mul_div, eq_div_iff hcR.ne']
      linarith
    have hx_pos : 0 < toReal x := lt_trans (by positivity) hx_lo
    have hx2_hi : (toReal x) ^ 2 < (2 : ℝ) ^ (2 * e_hi) := by
      rw [show (2 * e_hi : ℤ) = e_hi + e_hi by ring, zpow_add₀ (by norm_num), sq]
      exact mul_lt_mul hx_hi (le_of_lt hx_hi) hx_pos (by positivity)
    rw [hrx', zpow_add₀ (by norm_num)]
    exact mul_lt_mul hg_hi (le_of_lt hx2_hi) (by positivity) (by positivity)


theorem beta10_exists : ∃ β10 : OK W0,
    InI 16317527 8646766 β10 ∧ |β10.norm| = 16317527 ∧
    ((β10.a : ZMod p0) = ((198509732882953 : ℤ) : ZMod p0) ∧
     (β10.b : ZMod p0) = ((236018434955597 : ℤ) : ZMod p0)) ∧
    (2 : ℝ) ^ (-2686 : ℤ) < toReal β10 ∧ toReal β10 < (2 : ℝ) ^ (-1663 : ℤ) := by
  let β1 : OK W0 := ⟨236840717, -26⟩
  have h1in : InI 7836299 7467528 β1 := by norm_num [InI, β1]
  have h1n : |β1.norm| = 7836299 := by norm_num [β1, OK.norm, W0]
  have h1m : (β1.a : ZMod p0) = ((236840717 : ℤ) : ZMod p0) ∧
      (β1.b : ZMod p0) = ((331914313984467 : ℤ) : ZMod p0) := by
    refine ⟨rfl, ?_⟩
    change ((-26 : ℤ) : ZMod p0) = ((331914313984467 : ℤ) : ZMod p0)
    rw [show (-26 : ℤ) = 331914313984467 - (p0 : ℤ) by norm_num [p0]]
    simp
  have h1gb := gamma_bounds_neg (u := 236840717) (v := -26) (c := 1) (m_lo := -6) (m_hi := -5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1l : (2 : ℝ) ^ (-6 : ℤ) < toReal β1 := by simpa [β1] using h1gb.1
  have h1h : toReal β1 < (2 : ℝ) ^ (-5 : ℤ) := by simpa [β1] using h1gb.2
  obtain ⟨β2, h2in, h2n, h2m, h2l, h2h⟩ := step_ok h1in h1n h1m h1l h1h
    6732187 6118726 36079943113915 3960799 61407582017401 301404403575909 (0) (1) 10466537839 331914313983344
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 0) (m_hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 0) (m_hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β3, h3in, h3n, h3m, h3l, h3h⟩ := step_ok h2in h2n h2m h2l h2h
    14052523 5209546 114421442498745 12561007 45322341802969 280554309228198 (2) (3) 318460267341464 1476964
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 2) (m_hi := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 2) (m_hi := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β4, h4in, h4n, h4m, h4l, h4h⟩ := step_ok h3in h3n h3m h3l h3h
    6239017 744836 16876329259670 1852657 11616082509737 235490397638680 (1) (2) 141440532451922 432127641353
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 1) (m_hi := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 1) (m_hi := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β5, h5in, h5n, h5m, h5l, h5h⟩ := step_ok h4in h4n h4m h4l h4h
    13698377 9053966 103819593141963 11397152 38925333126289 320386518791532 (2) (3) 145320095487561 102409677626767
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 2) (m_hi := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 2) (m_hi := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β6, h6in, h6n, h6m, h6l, h6h⟩ := step_ok h5in h5n h5m h5l h5h
    1966969 1083436 12686129333998 1392665 187645532434129 202400731916729 (-3) (-2) 312839583418468 263466485001814
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := -3) (m_hi := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := -3) (m_hi := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β7, h7in, h7n, h7m, h7l, h7h⟩ := step_ok h6in h6n h6m h6l h6h
    7868441 6275354 193672148233076 21261025 3868967046961 118887278335969 (6) (7) 162844613836110 222680812445399
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 6) (m_hi := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 6) (m_hi := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β8, h8in, h8n, h8m, h8l, h8h⟩ := step_ok h7in h7n h7m h7l h7h
    3700609 2283601 11807110249607 1296165 61912363770481 9355123136888 (-2) (-1) 265154503575129 262360163776972
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := -2) (m_hi := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := -2) (m_hi := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β9, h9in, h9n, h9m, h9l, h9h⟩ := step_ok h8in h8n h8m h8l h8h
    6146923 3591338 108947473534421 11960083 13694506970881 218100800960869 (3) (4) 54153241759181 99983786080339
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β10, h10in, h10n, h10m, h10l, h10h⟩ := step_ok h9in h9n h9m h9l h9h
    16317527 8646766 365120431209535 40082349 37784662367929 286757591549393 (4) (5) 198509732882953 236018434955597
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 4) (m_hi := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 4) (m_hi := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  exact ⟨β10, h10in, h10n, h10m, h10l, h10h⟩

theorem beta20_exists : ∃ β20 : OK W0,
    |β20.norm| = 1 ∧ (β20.b : ZMod p0) = 0 ∧
    (2 : ℝ) ^ (-2749762 : ℤ) < toReal β20 ∧ toReal β20 < (2 : ℝ) ^ (-1701187 : ℤ) := by
  obtain ⟨β10, h10in, h10n, h10m, h10l, h10h⟩ := beta10_exists
  obtain ⟨β11, h11in, h11n, h11m, h11l, h11h⟩ := step_ok h10in h10n h10m h10l h10h
    10274123 4402260 193667203874357 21260483 266261687395729 298103939262511 (0) (1) 185539265765108 322452037278395
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 0) (m_hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 0) (m_hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β12, h12in, h12n, h12m, h12l, h12h⟩ := step_ok h11in h11n h11m h11l h11h
    9187033 8731068 760052502252982 83437373 105557603419129 321041664071712 (3) (4) 130036637658558 144274523596469
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β13, h13in, h13n, h13m, h13l, h13h⟩ := step_ok h12in h12n h12m h12l h12h
    1602403 835143 2267482952883 248924 84401575343089 290195349288113 (-5) (-4) 208260306662917 220300033526430
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := -5) (m_hi := -4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := -5) (m_hi := -4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β14, h14in, h14n, h14m, h14l, h14h⟩ := step_ok h13in h13n h13m h13l h13h
    3376957 524739 240655884782435 26418826 2567695374409 233518706460977 (7) (8) 277096022117734 21242720638853
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 7) (m_hi := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 7) (m_hi := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β15, h15in, h15n, h15m, h15l, h15h⟩ := step_ok h14in h14n h14m h14l h14h
    6064729 5382829 52845397345318 5801285 11403838579849 38450301244551 (3) (4) 70925825937861 319577992251455
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 3) (m_hi := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β16, h16in, h16n, h16m, h16l, h16h⟩ := step_ok h15in h15n h15m h15l h15h
    7761547 7438430 14740145348050 1618149 36780937843441 260874538112552 (-1) (0) 27866557195522 106903131791220
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := -1) (m_hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := -1) (m_hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β17, h17in, h17n, h17m, h17l, h17h⟩ := step_ok h16in h16n h16m h16l h16h
    12083443 8725392 1494422001495179 164055306 60241611833209 15552602258268 (5) (6) 121964852008925 271648667443449
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 5) (m_hi := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 5) (m_hi := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β18, h18in, h18n, h18m, h18l, h18h⟩ := step_ok h17in h17n h17m h17l h17h
    8059241 7171703 17179902306457 1885979 146009594734249 86730215319481 (-3) (-2) 262252854537980 209814207346384
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := -3) (m_hi := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := -3) (m_hi := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β19, h19in, h19n, h19m, h19l, h19h⟩ := step_ok h18in h18n h18m h18l h18h
    1667059 940758 970762742567568 106568813 64951365496081 41461155416661 (4) (5) 22111143394074 20265671273977
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 4) (m_hi := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 4) (m_hi := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  obtain ⟨β20, h20in, h20n, h20m, h20l, h20h⟩ := step_ok h19in h19n h19m h19l h19h
    1 0 2609136023954817 286426865 2779085709481 33667727654796 (10) (11) 54323239595806 0
    (by norm_num) (by norm_num [p0]) (by norm_num [OK.norm, W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [W0])
    (gamma_bounds_pos (m_lo := 10) (m_hi := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (gamma_bounds_pos (m_lo := 10) (m_hi := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [p0, W0]) (by norm_num [p0, W0])
  exact ⟨β20, h20n, h20m.2, h20l, h20h⟩

noncomputable def unitOfNormAbs {x : OK W0} (hx : |x.norm| = 1) : (OK W0)ˣ where
  val := x
  inv := if x.norm = 1 then x.conj else -x.conj
  val_inv := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp hx with h1 | hm1
    · simp only [h1, ↓reduceIte, OK.mul_conj]
      apply OK.ext
      · simp
      · simp
    · have hne : x.norm ≠ 1 := by omega
      simp only [hne, ↓reduceIte, mul_neg, OK.mul_conj]
      apply OK.ext
      · simp [hm1]
      · simp
  inv_val := by
    rw [mul_comm]
    rcases abs_eq (zero_le_one' ℤ) |>.mp hx with h1 | hm1
    · simp only [h1, ↓reduceIte, OK.mul_conj]
      apply OK.ext
      · simp
      · simp
    · have hne : x.norm ≠ 1 := by omega
      simp only [hne, ↓reduceIte, mul_neg, OK.mul_conj]
      apply OK.ext
      · simp [hm1]
      · simp

theorem eta_exists : ∃ η : (OK W0)ˣ,
    (p0 : ℤ) ∣ η.val.b ∧ (2 : ℝ) ^ (1701187 : ℕ) < toReal η.val ∧
    toReal η.val < (2 : ℝ) ^ (2749762 : ℕ) := by
  obtain ⟨β20, h20n, h20b, h20l, h20h⟩ := beta20_exists
  let uβ := unitOfNormAbs h20n
  have hmul : toReal uβ.val * toReal uβ⁻¹.val = 1 := by
    rw [← toReal_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, toReal_one]
  have hpos : 0 < toReal uβ.val := lt_trans (by positivity) h20l
  have hinv_eq : toReal uβ⁻¹.val = (toReal uβ.val)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  refine ⟨uβ⁻¹, ?_, ?_, ?_⟩
  · have hb_dvd : (p0 : ℤ) ∣ β20.b := (ZMod.intCast_zmod_eq_zero_iff_dvd β20.b p0).mp h20b
    change (p0 : ℤ) ∣ (if β20.norm = 1 then β20.conj else -β20.conj).b
    split_ifs <;> simp [OK.conj, hb_dvd]
  · have hlt : toReal uβ.val < (2 : ℝ) ^ (-1701187 : ℤ) := h20h
    rw [show (-1701187 : ℤ) = -((1701187 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at hlt
    rw [hinv_eq]
    exact lt_inv_of_lt_inv₀ hpos (by simpa using hlt)
  · have hgt : (2 : ℝ) ^ (-2749762 : ℤ) < toReal uβ.val := h20l
    rw [show (-2749762 : ℤ) = -((2749762 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at hgt
    rw [hinv_eq]
    exact inv_lt_of_inv_lt₀ (by positivity) (by simpa using hgt)

theorem unit_gt_one_gt_two {u : OK W0} (hu : |u.norm| = 1) (h1 : 1 < toReal u) :
    2 < toReal u := by
  have hmul : toReal u * toReal u.conj = (u.norm : ℝ) := toReal_mul_conj u
  have hnormR : |(u.norm : ℝ)| = 1 := by exact_mod_cast hu
  have hconj_abs : |toReal u.conj| < 1 := by
    have h1' : |toReal u| * |toReal u.conj| = 1 := by
      rw [← abs_mul, hmul, hnormR]
    have hu_pos : 0 < toReal u := by linarith
    rw [abs_of_pos hu_pos] at h1'
    have hc_eq : |toReal u.conj| = (toReal u)⁻¹ := eq_inv_of_mul_eq_one_right h1'
    rw [hc_eq]
    exact inv_lt_one_of_one_lt₀ h1
  have ⟨hc_lo, hc_hi⟩ := abs_lt.mp hconj_abs
  have hdiff : toReal u - toReal u.conj = (u.b : ℝ) * Real.sqrt p0 := by
    rw [toReal_conj]
    simp only [toReal, ωR]
    ring
  have hsqrt_pos : 0 < Real.sqrt p0 := by
    have ⟨hs, _⟩ := sqrt_p0_bounds
    linarith
  have hb_pos : 0 < (u.b : ℝ) := by
    have hprod : 0 < (u.b : ℝ) * Real.sqrt p0 := by linarith
    exact pos_of_mul_pos_left hprod hsqrt_pos.le
  have hb_int : (1 : ℤ) ≤ u.b := Int.cast_pos.mp hb_pos
  have hb_R : (1 : ℝ) ≤ (u.b : ℝ) := by exact_mod_cast hb_int
  have ⟨hs_lo, _⟩ := sqrt_p0_bounds
  have hprod_lo : (18218515 : ℝ) < (u.b : ℝ) * Real.sqrt p0 := by nlinarith
  linarith

theorem units_finite_le (B : ℝ) (hB : 1 ≤ B) :
    Set.Finite { u : OK W0 | |u.norm| = 1 ∧ 1 ≤ toReal u ∧ toReal u ≤ B } := by
  let N : ℤ := (Nat.ceil B : ℤ) + 2
  have hBN : B + 1 < (N : ℝ) := by
    have : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    push_cast [N]
    linarith
  let box : Set (OK W0) :=
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : OK W0)) ''
      ((Finset.Icc (-(2 * N)) (2 * N) ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  have hbox_fin : box.Finite := (Finset.finite_toSet _).image _
  have hsub : { u : OK W0 | |u.norm| = 1 ∧ 1 ≤ toReal u ∧ toReal u ≤ B } ⊆ box := by
    intro u ⟨hu, h1, h2⟩
    have hmul : toReal u * toReal u.conj = (u.norm : ℝ) := toReal_mul_conj u
    have hnormR : |(u.norm : ℝ)| = 1 := by exact_mod_cast hu
    have hconj_abs : |toReal u.conj| ≤ 1 := by
      have h1' : |toReal u| * |toReal u.conj| = 1 := by rw [← abs_mul, hmul, hnormR]
      rw [abs_of_nonneg (by linarith)] at h1'
      rw [eq_inv_of_mul_eq_one_right h1']
      exact inv_le_one_of_one_le₀ h1
    have ⟨hc_lo, hc_hi⟩ := abs_le.mp hconj_abs
    have hdiff : toReal u - toReal u.conj = (u.b : ℝ) * Real.sqrt p0 := by
      rw [toReal_conj]; simp only [toReal, ωR]; ring
    have hsum : toReal u + toReal u.conj = (2 * u.a + u.b : ℝ) := by
      rw [toReal_conj]; simp only [toReal, ωR]; ring
    have ⟨hs_lo, _⟩ := sqrt_p0_bounds
    have hsqrt_gt1 : 1 < Real.sqrt p0 := by linarith
    have hb_abs : |(u.b : ℝ)| ≤ B + 1 := by
      have h1' : |(u.b : ℝ) * Real.sqrt p0| ≤ B + 1 := by
        rw [← hdiff, abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt p0)] at h1'
      have h2' : |(u.b : ℝ)| * 1 ≤ |(u.b : ℝ)| * Real.sqrt p0 :=
        mul_le_mul_of_nonneg_left hsqrt_gt1.le (abs_nonneg _)
      linarith
    have hb_int : -N ≤ u.b ∧ u.b ≤ N := by
      have ⟨h1', h2'⟩ := abs_le.mp hb_abs
      constructor
      · exact_mod_cast (by linarith : (-(N : ℝ)) ≤ (u.b : ℝ))
      · exact_mod_cast (by linarith : (u.b : ℝ) ≤ (N : ℝ))
    have ha_abs : |(2 * u.a + u.b : ℝ)| ≤ B + 1 := by
      rw [← hsum, abs_le]; constructor <;> linarith
    have ha_int : -(2 * N) ≤ u.a ∧ u.a ≤ 2 * N := by
      have h2a : |(u.a : ℝ)| ≤ (N : ℝ) + (N : ℝ) := by
        have htri : |(2 * (u.a : ℝ))| ≤ |(2 * (u.a : ℝ) + (u.b : ℝ))| + |(u.b : ℝ)| := by
          calc |(2 * (u.a : ℝ))| = |(2 * (u.a : ℝ) + (u.b : ℝ)) - (u.b : ℝ)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        have h2a' : 2 * |(u.a : ℝ)| ≤ (B + 1) + (B + 1) := by
          have : |(2 * (u.a : ℝ))| = 2 * |(u.a : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have : |(2 * (u.a : ℝ) + (u.b : ℝ))| ≤ B + 1 := by simpa [Int.cast_add, Int.cast_mul] using ha_abs
          linarith
        linarith
      have ⟨h1'', h2''⟩ := abs_le.mp h2a
      constructor
      · exact_mod_cast (by linarith : (-(2 * (N : ℝ))) ≤ (u.a : ℝ))
      · exact_mod_cast (by linarith : (u.a : ℝ) ≤ 2 * (N : ℝ))
    refine ⟨(u.a, u.b), ?_, by cases u; rfl⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨ha_int, hb_int⟩
  exact hbox_fin.subset hsub

theorem exists_zpow_between {ε x : ℝ} (hε : 1 < ε) (hx : 0 < x) :
    ∃ k : ℤ, ε ^ k ≤ x ∧ x < ε ^ (k + 1) := by
  have helper : ∀ y : ℝ, 1 ≤ y → ∃ m : ℕ, ε ^ m ≤ y ∧ y < ε ^ (m + 1) := by
    intro y hy
    have hpow : ∃ n : ℕ, y < ε ^ n := pow_unbounded_of_one_lt y hε
    classical
    let n := Nat.find hpow
    have hn : y < ε ^ n := Nat.find_spec hpow
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, pow_zero] at hn; linarith
    have hm : ¬ y < ε ^ (n - 1) := Nat.find_min hpow (by omega)
    refine ⟨n - 1, not_lt.mp hm, ?_⟩
    rwa [Nat.sub_add_cancel hn0]
  by_cases h1 : 1 ≤ x
  · obtain ⟨m, hm1, hm2⟩ := helper x h1
    refine ⟨(m : ℤ), by simpa using hm1, ?_⟩
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
    exact hm2
  · have hx1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr (le_of_not_ge h1)
    obtain ⟨m, hm1, hm2⟩ := helper x⁻¹ hx1
    by_cases heq : ε ^ m = x⁻¹
    · refine ⟨-(m : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast, heq, inv_inv]
      · rw [show -(m : ℤ) + 1 = -((m : ℤ) - 1) by ring, zpow_neg,
            zpow_sub₀ (by linarith), zpow_one, zpow_natCast, heq, inv_div,
            div_eq_mul_inv, inv_inv]
        nlinarith
    · have hm1' : ε ^ m < x⁻¹ := lt_of_le_of_ne hm1 heq
      have hlo : x < ε ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact lt_inv_of_lt_inv₀ (by positivity) (by simpa using hm1')
      have hhi : ε ^ (-((m + 1 : ℕ) : ℤ)) < x := by
        rw [zpow_neg, zpow_natCast]
        exact inv_lt_of_inv_lt₀ (by positivity) (by simpa using hm2)
      refine ⟨-((m + 1 : ℕ) : ℤ), hhi.le, ?_⟩
      push_cast
      rwa [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring]

theorem units_in_Op : ∀ u : (OK W0)ˣ, (p0 : ℤ) ∣ u.val.b := by
  have toReal_zpow : ∀ (u : (OK W0)ˣ) (k : ℤ), toReal (u ^ k).val = (toReal u.val) ^ k := by
    intro u k
    cases k with
    | ofNat m =>
      change toReal (u ^ m).val = (toReal u.val) ^ (m : ℤ)
      rw [Units.val_pow_eq_pow_val, toReal_pow, zpow_natCast]
    | negSucc m =>
      have hmul : toReal (u ^ Int.negSucc m).val * toReal (u ^ (m + 1)).val = 1 := by
        rw [← toReal_mul, ← Units.val_mul, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl,
            ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, toReal_one]
      have hp : toReal (u ^ (m + 1)).val = (toReal u.val) ^ (m + 1) := by
        rw [Units.val_pow_eq_pow_val, toReal_pow]
      calc toReal (u ^ Int.negSucc m).val
          = (toReal (u ^ (m + 1)).val)⁻¹ := eq_inv_of_mul_eq_one_left hmul
        _ = (toReal u.val) ^ Int.negSucc m := by
            rw [hp, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  obtain ⟨η, hηb, hη_gt, hη_lt⟩ := eta_exists
  have hη1 : 1 < toReal η.val := lt_trans (by
    have : (1 : ℝ) < (2 : ℝ) ^ (1701187 : ℕ) := one_lt_pow₀ (by norm_num) (by norm_num)
    exact this) hη_gt
  let S : Set (OK W0) := { u : OK W0 | |u.norm| = 1 ∧ 1 < toReal u ∧ toReal u ≤ toReal η.val }
  have hS_fin : S.Finite := (units_finite_le (toReal η.val) hη1.le).subset fun u ⟨h1, h2, h3⟩ =>
    ⟨h1, h2.le, h3⟩
  have hS_ne : S.Nonempty := ⟨η.val, OK.unit_norm_abs η, hη1, le_rfl⟩
  classical
  obtain ⟨ε0, hε0S, hε0min⟩ := hS_fin.toFinset.exists_min_image toReal
    (by simpa [Set.Finite.mem_toFinset] using hS_ne)
  rw [Set.Finite.mem_toFinset] at hε0S
  rcases hε0S with ⟨hε0_norm, hε0_gt1, hε0_le⟩
  let ε : (OK W0)ˣ := unitOfNormAbs hε0_norm
  have hε0_eq : ε.val = ε0 := rfl
  have hε2 : (2 : ℝ) < toReal ε.val := unit_gt_one_gt_two hε0_norm hε0_gt1
  have hgen : ∀ u : (OK W0)ˣ, 0 < toReal u.val → ∃ k : ℤ, u = ε ^ k := by
    intro u hu_pos
    obtain ⟨k, hk1, hk2⟩ := exists_zpow_between hε0_gt1 hu_pos
    let v := u * ε ^ (-k)
    have hv_real : toReal v.val = toReal u.val * (toReal ε.val) ^ (-k) := by
      rw [Units.val_mul, toReal_mul, toReal_zpow]
    have hv1 : 1 ≤ toReal v.val := by
      rw [hv_real, zpow_neg, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hk1
    have hv_lt : toReal v.val < toReal ε.val := by
      rw [hv_real, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      rw [← hε0_eq, zpow_add_one₀ (by linarith : toReal ε.val ≠ 0), mul_comm] at hk2
      exact hk2
    have hv_eq1 : toReal v.val = 1 := by
      by_contra hne
      have hv_gt1 : 1 < toReal v.val := lt_of_le_of_ne hv1 (Ne.symm hne)
      have hvS : v.val ∈ hS_fin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨OK.unit_norm_abs v, hv_gt1, le_trans hv_lt.le hε0_le⟩
      have hmin := hε0min v.val hvS
      rw [← hε0_eq] at hmin
      exact not_lt.mpr hmin hv_lt
    have hv_one : v = 1 := Units.ext (toReal_injective (by rw [hv_eq1, Units.val_one, toReal_one]))
    refine ⟨k, ?_⟩
    calc u = v * ε ^ k := by
          dsimp [v]; rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = ε ^ k := by rw [hv_one, one_mul]
  obtain ⟨k, hk⟩ := hgen η (lt_trans (by positivity) hη_gt)
  have hk_pos : 0 < k := by
    by_contra hle
    push Not at hle
    have hle1 : toReal η.val ≤ 1 := by
      rw [hk, toReal_zpow]
      exact zpow_le_one_of_nonpos₀ hε0_gt1.le hle
    exact hη1.not_ge hle1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk_pos.le).symm⟩
  have hm_pos : 0 < m := by omega
  have hm_lt_p0 : m < p0 := by
    have h2m : (2 : ℝ) ^ m < (2 : ℝ) ^ (2749762 : ℕ) := by
      have h1' : (2 : ℝ) ^ m < (toReal ε.val) ^ m := pow_lt_pow_left₀ hε2 (by norm_num) hm_pos.ne'
      have h2' : (toReal ε.val) ^ m = toReal η.val := by
        rw [hk, toReal_zpow, zpow_natCast]
      exact lt_trans h1' (h2'.symm ▸ hη_lt)
    have hm_lt : m < 2749762 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2m
    have hp_big : 2749762 < p0 := by norm_num [p0]
    omega
  have hε_b : (p0 : ℤ) ∣ ε.val.b := by
    let δ : OK W0 := ⟨-1, 2⟩
    have hδ_sq : δ ^ 2 = (p0 : OK W0) := by
      apply OK.ext
      · simp only [sq, OK.mul_a, δ, OK.natCast_a]
        linarith [p0_eq_W0]
      · simp [sq, δ]
    have hδ_pow_b : ∀ j : ℕ, 2 ≤ j → ((δ ^ j).b : ZMod p0) = 0 := by
      intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      rw [pow_add, hδ_sq]
      simp [OK.mul_b]
    let s : ℤ := 2 * ε.val.a + ε.val.b
    let t : ℤ := ε.val.b
    have h2ε : (⟨2, 0⟩ : OK W0) * ε.val = (s : OK W0) + (t : OK W0) * δ := by
      apply OK.ext
      · change 2 * ε.val.a + W0 * 0 * ε.val.b = s + (t * δ.a + W0 * 0 * δ.b)
        dsimp [s, t, δ]; ring
      · change 2 * ε.val.b + 0 * ε.val.a + 0 * ε.val.b = 0 + (t * δ.b + 0 * δ.a + 0 * δ.b)
        dsimp [s, t, δ]; ring
    have hpow_eq : (⟨2, 0⟩ : OK W0) ^ m * η.val = ((s : OK W0) + (t : OK W0) * δ) ^ m := by
      rw [← h2ε, mul_pow, hk, zpow_natCast, Units.val_pow_eq_pow_val]
    have hbin : ((s : OK W0) + (t : OK W0) * δ) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℤ) : OK W0) * ((s ^ (m - j) : ℤ) : OK W0) *
            ((t ^ j : ℤ) : OK W0) * δ ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs' : (s : OK W0) ^ (m - j) = ((s ^ (m - j) : ℤ) : OK W0) := by push_cast; rfl
      have ht' : (t : OK W0) ^ j = ((t ^ j : ℤ) : OK W0) := by push_cast; rfl
      have hc' : ((m.choose j : ℤ) : OK W0) = ((m.choose j : ℕ) : OK W0) := by push_cast; rfl
      rw [mul_pow, hs', ht', hc']
      ring
    have hb_sum : ∀ (S : Finset ℕ) (f : ℕ → OK W0),
        (∑ j ∈ S, f j).b = ∑ j ∈ S, (f j).b := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    have hLHS : (((⟨2, 0⟩ : OK W0) ^ m * η.val).b : ZMod p0) = 0 := by
      have hb2 : ((⟨2, 0⟩ : OK W0) ^ m * η.val).b = (2 ^ m : ℤ) * η.val.b := by
        have h2p : (⟨2, 0⟩ : OK W0) ^ m = ⟨2 ^ m, 0⟩ := by
          change ((2 : ℤ) : OK W0) ^ m = ((2 ^ m : ℤ) : OK W0)
          push_cast; rfl
        rw [h2p, OK.mul_b]
        ring
      rw [hb2, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd η.val.b p0).mpr hηb, mul_zero]
    have hRHS : ((((s : OK W0) + (t : OK W0) * δ) ^ m).b : ZMod p0) =
        (m : ZMod p0) * (s : ZMod p0) ^ (m - 1) * (t : ZMod p0) * 2 := by
      rw [hbin, hb_sum, Int.cast_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (((((m.choose j : ℤ) : OK W0) * ((s ^ (m - j) : ℤ) : OK W0) *
              ((t ^ j : ℤ) : OK W0) * δ ^ j).b : ℤ) : ZMod p0) =
          if j = 1 then (m : ZMod p0) * (s : ZMod p0) ^ (m - 1) * (t : ZMod p0) * 2 else 0 := by
        intro j hj
        have hmul_b : ∀ (c : ℤ) (x : OK W0), ((c : OK W0) * x).b = c * x.b := by
          intro c x; simp [OK.mul_b]
        rw [← Int.cast_mul (m.choose j : ℤ) (s ^ (m - j)),
            ← Int.cast_mul _ (t ^ j), hmul_b]
        rcases j with _ | _ | j
        · simp
        · simp only [↓reduceIte, δ, Nat.zero_add, pow_one]
          push_cast; rw [Nat.choose_one_right]
          try ring
        · have hj2 : 2 ≤ j + 2 := by omega
          simp only [show j + 2 ≠ 1 by omega, ↓reduceIte, Int.cast_mul, hδ_pow_b (j + 2) hj2,
            mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hm_pos]
    have hprod0 : (m : ZMod p0) * (s : ZMod p0) ^ (m - 1) * (t : ZMod p0) * 2 = 0 := by
      rw [← hRHS, ← hpow_eq, hLHS]
    have : Fact p0.Prime := ⟨p0_prime⟩
    have hm0 : (m : ZMod p0) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt_p0
    have h20 : (2 : ZMod p0) ≠ 0 := by
      change ((2 : ℕ) : ZMod p0) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by linarith [p0_gt_five])
    have hs0 : (s : ZMod p0) ≠ 0 := by
      intro hs_zero
      have hps : (p0 : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s p0).mp hs_zero
      have hst : s ^ 2 - (p0 : ℤ) * t ^ 2 = 4 * ε.val.norm := by
        have hpW := p0_eq_W0
        simp only [s, t, OK.norm]
        linear_combination -ε.val.b ^ 2 * hpW
      have hp4 : (p0 : ℤ) ∣ 4 * ε.val.norm := by
        rw [← hst]
        exact dvd_sub (dvd_pow hps two_ne_zero) (dvd_mul_right _ _)
      have hp4_abs : (p0 : ℤ) ∣ 4 := by
        rcases abs_eq (zero_le_one' ℤ) |>.mp hε0_norm with h1 | hm1
        · simpa [hε0_eq, h1] using hp4
        · have : 4 * ε.val.norm = -4 := by change 4 * ε0.norm = -4; linarith
          rw [this] at hp4
          exact dvd_neg.mp hp4
      have : (p0 : ℤ) ≤ 4 := Int.le_of_dvd (by norm_num) hp4_abs
      have := p0_gt_five
      omega
    have ht0 : (t : ZMod p0) = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' hm0
          · exact absurd h'' (pow_ne_zero (m - 1) hs0)
        · exact h'
      · exact absurd h h20
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ε.val.b p0).mp ht0
  have hε_inv_b : (p0 : ℤ) ∣ ε⁻¹.val.b := by
    have hnorm : |ε.val.norm| = 1 := OK.unit_norm_abs ε
    have hinv_b : ε⁻¹.val.b = -ε.val.norm * ε.val.b := by
      have h2 : ε⁻¹.val = (ε.val.norm : OK W0) * ε.val.conj := by
        have h3 : (ε.val.norm : OK W0) * (⟨ε.val.norm, 0⟩ : OK W0) = 1 := by
          apply OK.ext
          · simp only [OK.mul_a, OK.intCast_a, OK.intCast_b, mul_zero, add_zero, OK.one_a]
            rcases abs_eq (zero_le_one' ℤ) |>.mp hnorm with h | h <;> simp [h]
          · simp
        calc ε⁻¹.val = ε⁻¹.val * 1 := (mul_one _).symm
          _ = ε⁻¹.val * (ε.val * ((ε.val.norm : OK W0) * ε.val.conj)) := by
                rw [mul_left_comm ε.val, OK.mul_conj, h3]
          _ = (ε⁻¹.val * ε.val) * ((ε.val.norm : OK W0) * ε.val.conj) := by ring
          _ = (ε.val.norm : OK W0) * ε.val.conj := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [h2]
      simp [OK.mul_b, OK.conj]
    rw [hinv_b]
    exact dvd_mul_of_dvd_right hε_b _
  have hzpow_b : ∀ k : ℤ, (p0 : ℤ) ∣ (ε ^ k).val.b := by
    have hnat : ∀ (x : (OK W0)ˣ), (p0 : ℤ) ∣ x.val.b → ∀ m : ℕ, (p0 : ℤ) ∣ (x ^ m).val.b := by
      intro x hx m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Units.val_mul, OK.mul_b]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left ih _))
          (dvd_mul_of_dvd_right hx _)
    intro k
    cases k with
    | ofNat m => simpa using hnat ε hε_b m
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow]
      exact hnat ε⁻¹ hε_inv_b (m + 1)
  intro u
  have hu_ne : toReal u.val ≠ 0 := by
    intro h0
    have h1 : toReal u.val * toReal u.inv = 1 := by rw [← toReal_mul, u.val_inv, toReal_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  rcases lt_or_gt_of_ne hu_ne with hneg | hpos
  · obtain ⟨k, hk⟩ := hgen (-u) (by simpa [Units.val_neg] using neg_pos.mpr hneg)
    have hu_eq : u.val = -((ε ^ k).val) := by
      have := congrArg Units.val hk
      simpa [Units.val_neg] using neg_eq_iff_eq_neg.mp this
    rw [hu_eq, OK.neg_b]
    exact dvd_neg.mpr (hzpow_b k)
  · obtain ⟨k, hk⟩ := hgen u hpos
    rw [hk]
    exact hzpow_b k

/-! ## Step 3A: Truncated power series `E_poly`, `F_poly`, and `logDeriv` -/

section TruncPoly

open Polynomial

noncomputable def E_poly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range ((p - 1) / 2 + 2), (((k + 1).factorial : ZMod p)⁻¹) • X ^ k

theorem E_poly_coeff (p k : ℕ) :
    (E_poly p).coeff k = if k < (p - 1) / 2 + 2 then ((k + 1).factorial : ZMod p)⁻¹ else 0 := by
  simp only [E_poly, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole,
    eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  simp

theorem E_poly_coeff_zero (p : ℕ) : (E_poly p).coeff 0 = 1 := by
  rw [E_poly_coeff]
  simp

theorem exists_poly_inv_mod_X_pow {K : Type*} [Field K] (P : K[X]) (hP0 : P.coeff 0 = 1) :
    ∀ m : ℕ, ∃ Q : K[X], ∀ k < m, (P * Q).coeff k = if k = 0 then 1 else 0
  | 0 => ⟨1, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | 1 => ⟨1, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hP0⟩
  | m + 2 => by
      obtain ⟨Q, hQ⟩ := exists_poly_inv_mod_X_pow P hP0 (m + 1)
      let c := (P * Q).coeff (m + 1)
      refine ⟨Q - C c * X ^ (m + 1), fun k hk => ?_⟩
      rw [mul_sub, coeff_sub, mul_left_comm, ← mul_assoc]
      by_cases hkm : k = m + 1
      · subst hkm
        rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_C_mul, hP0, mul_one]
        simp [c]
      · have hk' : k < m + 1 := by omega
        rw [coeff_mul_X_pow', if_neg (by omega), sub_zero]
        exact hQ k hk'

noncomputable def F_poly (p : ℕ) : (ZMod p)[X] :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    Classical.choose (exists_poly_inv_mod_X_pow (E_poly p) (E_poly_coeff_zero p) ((p - 1) / 2 + 2))
  else 1

theorem E_poly_mul_F_poly (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk : k < (p - 1) / 2 + 2) :
    (E_poly p * F_poly p).coeff k = if k = 0 then 1 else 0 := by
  have hdef : F_poly p =
      Classical.choose (exists_poly_inv_mod_X_pow (E_poly p) (E_poly_coeff_zero p) ((p - 1) / 2 + 2)) := by
    simp [F_poly, hp.out]
  rw [hdef]
  exact Classical.choose_spec
    (exists_poly_inv_mod_X_pow (E_poly p) (E_poly_coeff_zero p) ((p - 1) / 2 + 2)) k hk

theorem F_poly_coeff_zero (p : ℕ) [Fact p.Prime] : (F_poly p).coeff 0 = 1 := by
  have h := E_poly_mul_F_poly p 0 (by omega)
  rw [coeff_mul] at h
  simpa [E_poly_coeff_zero] using h

abbrev TruncPoly (p m : ℕ) := (ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ m}

noncomputable def mkT (p m : ℕ) : (ZMod p)[X] →+* TruncPoly p m :=
  Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ m})

theorem mkT_eq_iff (p m : ℕ) (P Q : (ZMod p)[X]) :
    mkT p m P = mkT p m Q ↔ ∀ k < m, P.coeff k = Q.coeff k := by
  rw [mkT, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

noncomputable def expP (p m : ℕ) (a : ZMod p) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range m, ((k.factorial : ZMod p)⁻¹ * a ^ k) • X ^ k

theorem expP_coeff (p m : ℕ) (a : ZMod p) (k : ℕ) :
    (expP p m a).coeff k = if k < m then (k.factorial : ZMod p)⁻¹ * a ^ k else 0 := by
  simp only [expP, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole,
    eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  simp

theorem zmod_factorial_ne_zero (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => (hp.out.dvd_factorial.mp hd).not_gt hk

theorem expP_mul (p m : ℕ) [hp : Fact p.Prime] (hm : m ≤ p) (a b : ZMod p) :
    mkT p m (expP p m a) * mkT p m (expP p m b) = mkT p m (expP p m (a + b)) := by
  rw [← map_mul, mkT_eq_iff]
  intro k hk
  rw [expP_coeff, if_pos hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hkp : k < p := lt_of_lt_of_le hk hm
  have hkf : (k.factorial : ZMod p) ≠ 0 := zmod_factorial_ne_zero p k hkp
  apply mul_left_cancel₀ hkf
  rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.factorial : ZMod p) * ((expP p m a).coeff i * (expP p m b).coeff (k - i)) =
      (k.choose i : ZMod p) * a ^ i * b ^ (k - i) := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have him : i < m := lt_of_le_of_lt hi_le hk
    have hkim : k - i < m := lt_of_le_of_lt (Nat.sub_le k i) hk
    have hif : (i.factorial : ZMod p) ≠ 0 := zmod_factorial_ne_zero p i (lt_of_le_of_lt hi_le hkp)
    have hkif : ((k - i).factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p (k - i) (lt_of_le_of_lt (Nat.sub_le k i) hkp)
    rw [expP_coeff, if_pos him, expP_coeff, if_pos hkim]
    have hch_nat : k.factorial = k.choose i * i.factorial * (k - i).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hi_le).symm
    have hch : (k.factorial : ZMod p) =
        (k.choose i : ZMod p) * (i.factorial : ZMod p) * ((k - i).factorial : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hch_nat
    calc (k.factorial : ZMod p) *
          (((i.factorial : ZMod p)⁻¹ * a ^ i) * (((k - i).factorial : ZMod p)⁻¹ * b ^ (k - i)))
        = (k.choose i : ZMod p) * ((i.factorial : ZMod p) * (i.factorial : ZMod p)⁻¹) *
            (((k - i).factorial : ZMod p) * ((k - i).factorial : ZMod p)⁻¹) *
            a ^ i * b ^ (k - i) := by rw [hch]; ring
      _ = (k.choose i : ZMod p) * a ^ i * b ^ (k - i) := by
            rw [mul_inv_cancel₀ hif, mul_inv_cancel₀ hkif, mul_one, mul_one]
  rw [Finset.sum_congr rfl hterm, add_pow]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem expP_pow (p m : ℕ) [Fact p.Prime] (hm : m ≤ p) (j : ℕ) :
    mkT p m (expP p m 1) ^ j = mkT p m (expP p m (j : ZMod p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, ← map_one (mkT p m), mkT_eq_iff]
    intro k hk
    rw [expP_coeff, if_pos hk]
    cases k with
    | zero => simp
    | succ k => rw [coeff_one, if_neg (Nat.succ_ne_zero k)]; simp
  | succ j ih =>
    rw [pow_succ, ih, expP_mul p m hm, Nat.cast_succ]

theorem comp_neg_X_coeff {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, coeff_add, hP, hQ]; ring
  | monomial m c =>
    simp only [monomial_comp, coeff_monomial]
    have hpow : (-X : R[X]) ^ m = C ((-1 : R) ^ m) * X ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
    rw [hpow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases hkm : m = k
    · subst hkm; simp [mul_comm]
    · simp [hkm, Ne.symm hkm]

theorem comp_C_mul_X_coeff {R : Type*} [CommRing R] (a : R) (P : R[X]) (k : ℕ) :
    (P.comp (C a * X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, coeff_add, hP, hQ]; ring
  | monomial m c =>
    simp only [monomial_comp, coeff_monomial, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
    by_cases hkm : m = k
    · subst hkm; simp [mul_comm]
    · simp [hkm, Ne.symm hkm]

noncomputable def E_scale (p : ℕ) (a : ZMod p) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range ((p - 1) / 2 + 2), (((k + 1).factorial : ZMod p)⁻¹ * a ^ k) • X ^ k

theorem E_scale_coeff (p : ℕ) (a : ZMod p) (k : ℕ) :
    (E_scale p a).coeff k =
      if k < (p - 1) / 2 + 2 then ((k + 1).factorial : ZMod p)⁻¹ * a ^ k else 0 := by
  simp only [E_scale, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole,
    eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  simp

theorem E_scale_one (p : ℕ) : E_scale p 1 = E_poly p := by
  ext k
  rw [E_scale_coeff, E_poly_coeff]
  split_ifs <;> simp

theorem E_scale_neg_one (p : ℕ) : E_scale p (-1) = (E_poly p).comp (-X) := by
  ext k
  rw [E_scale_coeff, comp_neg_X_coeff, E_poly_coeff]
  split_ifs <;> ring

theorem expP_sub_one (p : ℕ) (a : ZMod p) :
    mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) a - 1) =
      mkT p ((p - 1) / 2 + 2) (C a * X * E_scale p a) := by
  rw [mkT_eq_iff]
  intro k hk
  rw [coeff_sub, expP_coeff, if_pos hk, coeff_one]
  cases k with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul,
      E_scale_coeff, if_pos (by omega), pow_succ']
    ring

theorem expP_mul_E_neg (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) :
    mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1 * E_scale p (-1)) =
      mkT p ((p - 1) / 2 + 2) (E_poly p) := by
  set m := (p - 1) / 2 + 2
  have hm_le : m ≤ p := by omega
  rw [mkT_eq_iff]
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, E_poly_coeff, if_pos hk]
  have hkp1 : k + 1 < p := by omega
  have hkf : ((k + 1).factorial : ZMod p) ≠ 0 := zmod_factorial_ne_zero p (k + 1) hkp1
  apply mul_left_cancel₀ hkf
  rw [mul_inv_cancel₀ hkf, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((k + 1).factorial : ZMod p) *
        ((expP p m 1).coeff i * (E_scale p (-1)).coeff (k - i)) =
      ((k + 1).choose i : ZMod p) * (-1) ^ (k - i) := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hif : (i.factorial : ZMod p) ≠ 0 := zmod_factorial_ne_zero p i (by omega)
    have hkif : ((k - i + 1).factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p (k - i + 1) (by omega)
    rw [expP_coeff, if_pos (by omega), E_scale_coeff, if_pos (by omega), one_pow, mul_one]
    have hch_nat : (k + 1).factorial =
        (k + 1).choose i * i.factorial * (k - i + 1).factorial := by
      have hle : i ≤ k + 1 := by omega
      have hsub : k + 1 - i = k - i + 1 := by omega
      rw [← hsub]
      exact (Nat.choose_mul_factorial_mul_factorial hle).symm
    have hch : ((k + 1).factorial : ZMod p) =
        ((k + 1).choose i : ZMod p) * (i.factorial : ZMod p) *
          ((k - i + 1).factorial : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hch_nat
    calc ((k + 1).factorial : ZMod p) *
          ((i.factorial : ZMod p)⁻¹ * (((k - i + 1).factorial : ZMod p)⁻¹ * (-1) ^ (k - i)))
        = ((k + 1).choose i : ZMod p) * ((i.factorial : ZMod p) * (i.factorial : ZMod p)⁻¹) *
            (((k - i + 1).factorial : ZMod p) * ((k - i + 1).factorial : ZMod p)⁻¹) *
            (-1) ^ (k - i) := by rw [hch]; ring
      _ = ((k + 1).choose i : ZMod p) * (-1) ^ (k - i) := by
            rw [mul_inv_cancel₀ hif, mul_inv_cancel₀ hkif, mul_one, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow (1 : ZMod p) (-1 : ZMod p) (k + 1)
  rw [add_neg_cancel, zero_pow (by omega), Finset.sum_range_succ] at hbin
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one] at hbin
  have hneg : ∀ i ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ (k + 1 - i) * ((k + 1).choose i : ZMod p) =
      -(((k + 1).choose i : ZMod p) * (-1 : ZMod p) ^ (k - i)) := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hbin
  exact neg_add_eq_zero.mp hbin.symm

theorem F_neg_sub_F (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) :
    mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X) - F_poly p) =
      mkT p ((p - 1) / 2 + 2) X := by
  have hEF : mkT p ((p - 1) / 2 + 2) (E_poly p) * mkT p ((p - 1) / 2 + 2) (F_poly p) = 1 := by
    rw [← map_mul, ← map_one (mkT p ((p - 1) / 2 + 2)), mkT_eq_iff]
    intro k hk
    rw [E_poly_mul_F_poly p k hk, coeff_one]
  have hEF_neg : mkT p ((p - 1) / 2 + 2) (E_scale p (-1)) *
      mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X)) = 1 := by
    rw [E_scale_neg_one, ← map_mul, ← mul_comp, ← map_one (mkT p ((p - 1) / 2 + 2)), mkT_eq_iff]
    intro k hk
    rw [comp_neg_X_coeff, E_poly_mul_F_poly p k hk, coeff_one]
    split_ifs with h0 <;> simp [h0]
  have hexp_eq : mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1) =
      1 + mkT p ((p - 1) / 2 + 2) X * mkT p ((p - 1) / 2 + 2) (E_poly p) := by
    have h1 := expP_sub_one p 1
    rw [E_scale_one, map_one, one_mul, map_sub, map_one] at h1
    rw [map_mul] at h1
    linear_combination h1
  have hkey := expP_mul_E_neg p hp5
  rw [map_mul, hexp_eq] at hkey
  have hmul_key := congrArg
    (· * (mkT p ((p - 1) / 2 + 2) (F_poly p) * mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X)))) hkey
  have hLHS : (1 + mkT p ((p - 1) / 2 + 2) X * mkT p ((p - 1) / 2 + 2) (E_poly p)) *
      mkT p ((p - 1) / 2 + 2) (E_scale p (-1)) *
      (mkT p ((p - 1) / 2 + 2) (F_poly p) * mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X))) =
      mkT p ((p - 1) / 2 + 2) (F_poly p) + mkT p ((p - 1) / 2 + 2) X := by
    calc (1 + mkT p ((p - 1) / 2 + 2) X * mkT p ((p - 1) / 2 + 2) (E_poly p)) *
          mkT p ((p - 1) / 2 + 2) (E_scale p (-1)) *
          (mkT p ((p - 1) / 2 + 2) (F_poly p) * mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X)))
        = (mkT p ((p - 1) / 2 + 2) (E_scale p (-1)) *
            mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X))) * mkT p ((p - 1) / 2 + 2) (F_poly p) +
          mkT p ((p - 1) / 2 + 2) X *
            (mkT p ((p - 1) / 2 + 2) (E_poly p) * mkT p ((p - 1) / 2 + 2) (F_poly p)) *
            (mkT p ((p - 1) / 2 + 2) (E_scale p (-1)) *
              mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X))) := by ring
      _ = 1 * mkT p ((p - 1) / 2 + 2) (F_poly p) + mkT p ((p - 1) / 2 + 2) X * 1 * 1 := by
            rw [hEF, hEF_neg]
      _ = mkT p ((p - 1) / 2 + 2) (F_poly p) + mkT p ((p - 1) / 2 + 2) X := by ring
  have hRHS : mkT p ((p - 1) / 2 + 2) (E_poly p) *
      (mkT p ((p - 1) / 2 + 2) (F_poly p) * mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X))) =
      mkT p ((p - 1) / 2 + 2) ((F_poly p).comp (-X)) := by
    rw [← mul_assoc, hEF, one_mul]
  rw [hLHS, hRHS] at hmul_key
  rw [map_sub]
  linear_combination -hmul_key

theorem F_coeff_odd_eq_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (k : ℕ)
    (hk_odd : k % 2 = 1) (hk3 : 3 ≤ k) (hk_lt : k < (p - 1) / 2 + 2) :
    (F_poly p).coeff k = 0 := by
  have h := (mkT_eq_iff p ((p - 1) / 2 + 2) _ _).mp (F_neg_sub_F p hp5) k hk_lt
  rw [coeff_sub, comp_neg_X_coeff, coeff_X] at h
  have hk_ne1 : 1 ≠ k := by omega
  simp only [if_neg hk_ne1] at h
  have hpow : (-1 : ZMod p) ^ k = -1 := by
    rw [← Nat.div_add_mod k 2, hk_odd, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hpow] at h
  have h2F : (2 : ZMod p) * (F_poly p).coeff k = 0 := by linear_combination -h
  have h20 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  exact (mul_eq_zero.mp h2F).resolve_left h20

theorem X_mul_E_deriv_mul_F (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) :
    mkT p ((p - 1) / 2 + 1) (X * derivative (E_poly p) * F_poly p) =
      mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (-X) - 1) := by
  have hXE : mkT p ((p - 1) / 2 + 1) (X * derivative (E_poly p) + E_poly p) =
      mkT p ((p - 1) / 2 + 1) (1 + X * E_poly p) := by
    rw [mkT_eq_iff]
    intro k hk
    have hexp : (1 + X * E_poly p).coeff k = (expP p ((p - 1) / 2 + 2) 1).coeff k := by
      have h1 := (mkT_eq_iff p ((p - 1) / 2 + 2) _ _).mp (expP_sub_one p 1) k (by omega)
      rw [E_scale_one, coeff_sub, coeff_one, C_1, one_mul] at h1
      rw [coeff_add, coeff_one]
      linear_combination -h1
    rw [hexp, coeff_add, expP_coeff, if_pos (by omega), one_pow, mul_one, E_poly_coeff,
      if_pos (by omega)]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul, coeff_derivative, E_poly_coeff, if_pos (by omega)]
      have hk2ne : ((k + 2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hfac : ((k + 2).factorial : ZMod p) =
          ((k + 2 : ℕ) : ZMod p) * ((k + 1).factorial : ZMod p) := by
        push_cast [Nat.factorial_succ]; ring
      rw [hfac, mul_inv]
      calc ((k + 2 : ℕ) : ZMod p)⁻¹ * ((k + 1).factorial : ZMod p)⁻¹ * ((k : ZMod p) + 1) +
            ((k + 2 : ℕ) : ZMod p)⁻¹ * ((k + 1).factorial : ZMod p)⁻¹
          = (((k + 2 : ℕ) : ZMod p) * ((k + 2 : ℕ) : ZMod p)⁻¹) *
              ((k + 1).factorial : ZMod p)⁻¹ := by push_cast; ring
        _ = ((k + 1).factorial : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hk2ne, one_mul]
  have hEF : mkT p ((p - 1) / 2 + 1) (E_poly p) * mkT p ((p - 1) / 2 + 1) (F_poly p) = 1 := by
    rw [← map_mul, ← map_one (mkT p ((p - 1) / 2 + 1)), mkT_eq_iff]
    intro k hk
    exact E_poly_mul_F_poly p k (by omega) |>.trans (coeff_one).symm
  have hFneg : mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (-X) - F_poly p) =
      mkT p ((p - 1) / 2 + 1) X := by
    rw [mkT_eq_iff]
    intro k hk
    exact (mkT_eq_iff p ((p - 1) / 2 + 2) _ _).mp (F_neg_sub_F p hp5) k (by omega)
  have hmulF := congrArg (· * mkT p ((p - 1) / 2 + 1) (F_poly p)) hXE
  simp only [map_add, map_mul, map_one, add_mul, mul_assoc, hEF, mul_one, one_mul] at hmulF
  rw [map_mul, map_mul, mul_assoc (mkT p ((p - 1) / 2 + 1) X)]
  rw [map_sub] at hFneg
  rw [map_sub, map_one]
  linear_combination hmulF - hFneg

noncomputable def projT (p m : ℕ) : TruncPoly p (m + 1) →+* TruncPoly p m :=
  Ideal.Quotient.lift (I := Ideal.span {(X : (ZMod p)[X]) ^ (m + 1)}) (mkT p m) (by
    intro P hP
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at hP
    rw [← map_zero (mkT p m), mkT_eq_iff]
    intro k hk
    rw [coeff_zero]
    exact hP k (by omega))

@[simp] theorem projT_mkT (p m : ℕ) (P : (ZMod p)[X]) :
    projT p m (mkT p (m + 1) P) = mkT p m P := rfl

noncomputable def D_T (p m : ℕ) : TruncPoly p (m + 1) →+ TruncPoly p m :=
  QuotientAddGroup.lift (Ideal.span {(X : (ZMod p)[X]) ^ (m + 1)}).toAddSubgroup
    (AddMonoidHom.comp (mkT p m).toAddMonoidHom derivative.toAddMonoidHom) (by
      intro P hP
      change P ∈ Ideal.span {(X : (ZMod p)[X]) ^ (m + 1)} at hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change mkT p m (derivative (X ^ (m + 1) * H)) = 0
      rw [← map_zero (mkT p m), mkT_eq_iff]
      intro k hk
      rw [derivative_mul, derivative_X_pow, coeff_add, coeff_zero]
      have h1 : (C ((m + 1 : ℕ) : ZMod p) * X ^ (m + 1 - 1) * H).coeff k = 0 := by
        rw [Nat.add_sub_cancel, mul_assoc, mul_comm (X ^ m), ← mul_assoc]
        exact coeff_mul_X_pow' _ _ _ |>.trans (if_neg (by omega))
      have h2 : (X ^ (m + 1) * derivative H).coeff k = 0 := by
        rw [mul_comm]
        exact coeff_mul_X_pow' _ _ _ |>.trans (if_neg (by omega))
      rw [h1, h2, add_zero])

@[simp] theorem D_T_mkT (p m : ℕ) (P : (ZMod p)[X]) :
    D_T p m (mkT p (m + 1) P) = mkT p m (derivative P) := rfl

theorem D_T_mul (p m : ℕ) (x y : TruncPoly p (m + 1)) :
    D_T p m (x * y) = D_T p m x * projT p m y + projT p m x * D_T p m y := by
  induction x using Submodule.Quotient.induction_on with | _ P =>
  induction y using Submodule.Quotient.induction_on with | _ Q =>
  change D_T p m (mkT p (m + 1) (P * Q)) =
    D_T p m (mkT p (m + 1) P) * projT p m (mkT p (m + 1) Q) +
    projT p m (mkT p (m + 1) P) * D_T p m (mkT p (m + 1) Q)
  rw [D_T_mkT, D_T_mkT, D_T_mkT, projT_mkT, projT_mkT, derivative_mul, map_add, map_mul, map_mul]

theorem D_T_C (p m : ℕ) (c : ZMod p) : D_T p m (mkT p (m + 1) (C c)) = 0 := by
  rw [D_T_mkT, derivative_C, map_zero]

noncomputable def logDeriv {p m : ℕ} (u : (TruncPoly p (m + 1))ˣ) : TruncPoly p m :=
  D_T p m u.val * projT p m u⁻¹.val

theorem logDeriv_mul {p m : ℕ} (u v : (TruncPoly p (m + 1))ˣ) :
    logDeriv (u * v) = logDeriv u + logDeriv v := by
  simp only [logDeriv, Units.val_mul, mul_inv_rev, map_mul, D_T_mul]
  have hu : projT p m u.val * projT p m u⁻¹.val = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hv : projT p m v.val * projT p m v⁻¹.val = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc (D_T p m u.val * projT p m v.val + projT p m u.val * D_T p m v.val) *
        (projT p m v⁻¹.val * projT p m u⁻¹.val)
      = D_T p m u.val * projT p m u⁻¹.val * (projT p m v.val * projT p m v⁻¹.val) +
        D_T p m v.val * projT p m v⁻¹.val * (projT p m u.val * projT p m u⁻¹.val) := by ring
    _ = D_T p m u.val * projT p m u⁻¹.val + D_T p m v.val * projT p m v⁻¹.val := by
        rw [hu, hv, mul_one, mul_one]

theorem logDeriv_one {p m : ℕ} : logDeriv (1 : (TruncPoly p (m + 1))ˣ) = 0 := by
  have h := logDeriv_mul (1 : (TruncPoly p (m + 1))ˣ) 1
  rw [one_mul] at h
  linear_combination -h

theorem logDeriv_inv {p m : ℕ} (u : (TruncPoly p (m + 1))ˣ) :
    logDeriv u⁻¹ = -logDeriv u := by
  have h := logDeriv_mul u u⁻¹
  rw [mul_inv_cancel, logDeriv_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem logDeriv_prod {α : Type*} {p m : ℕ} (s : Finset α)
    (f : α → (TruncPoly p (m + 1))ˣ) :
    logDeriv (∏ a ∈ s, f a) = ∑ a ∈ s, logDeriv (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logDeriv_mul, ih]

theorem logDeriv_C {p m : ℕ} (u : (TruncPoly p (m + 1))ˣ) (c : ZMod p)
    (hu : u.val = mkT p (m + 1) (C c)) : logDeriv u = 0 := by
  rw [logDeriv, hu, D_T_C, zero_mul]

theorem logDeriv_E_scale (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (a : ZMod p)
    (u : (TruncPoly p ((p - 1) / 2 + 1))ˣ)
    (hu : u.val = mkT p ((p - 1) / 2 + 1) (E_scale p a)) :
    logDeriv u = mkT p ((p - 1) / 2)
      (∑ j ∈ Finset.range ((p - 1) / 2),
        ((-1 : ZMod p) ^ (j + 1) * (F_poly p).coeff (j + 1) * a ^ (j + 1)) • X ^ j) := by
  have hE_comp : mkT p ((p - 1) / 2 + 1) (E_scale p a) =
      mkT p ((p - 1) / 2 + 1) ((E_poly p).comp (C a * X)) := by
    rw [mkT_eq_iff]
    intro k hk
    rw [E_scale_coeff, if_pos (by omega), comp_C_mul_X_coeff, E_poly_coeff, if_pos (by omega)]
    ring
  have hF_inv : u⁻¹.val = mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (C a * X)) := by
    have hmul : mkT p ((p - 1) / 2 + 1) (E_scale p a) *
        mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (C a * X)) = 1 := by
      rw [hE_comp, ← map_mul, ← mul_comp, ← map_one (mkT p ((p - 1) / 2 + 1)), mkT_eq_iff]
      intro k hk
      rw [comp_C_mul_X_coeff, E_poly_mul_F_poly p k (by omega), coeff_one]
      split_ifs with h0 <;> simp [h0]
    have h1 : u.val * mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (C a * X)) = 1 := by rwa [hu]
    have h2 : u⁻¹.val * (u.val * mkT p ((p - 1) / 2 + 1) ((F_poly p).comp (C a * X))) =
        u⁻¹.val := by rw [h1, mul_one]
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h2
    exact h2.symm
  rw [logDeriv, hu, hF_inv, D_T_mkT, projT_mkT, ← map_mul, mkT_eq_iff]
  intro j hj
  have hj1 : j + 1 < (p - 1) / 2 + 1 := by omega
  have hX := (mkT_eq_iff p ((p - 1) / 2 + 1) _ _).mp (X_mul_E_deriv_mul_F p hp5) (j + 1) hj1
  have hderiv_comp : mkT p ((p - 1) / 2) (derivative (E_scale p a)) =
      mkT p ((p - 1) / 2) (C a * (derivative (E_poly p)).comp (C a * X)) := by
    rw [mkT_eq_iff]
    intro k hk
    have h1 := (mkT_eq_iff p ((p - 1) / 2 + 1) _ _).mp hE_comp (k + 1) (by omega)
    have hder : derivative ((E_poly p).comp (C a * X)) =
        C a * (derivative (E_poly p)).comp (C a * X) := by
      rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
        mul_one, mul_comm]
    rw [← hder, coeff_derivative, coeff_derivative, h1]
  have hmul_eq : (derivative (E_scale p a) * (F_poly p).comp (C a * X)).coeff j =
      (C a * (derivative (E_poly p)).comp (C a * X) * (F_poly p).comp (C a * X)).coeff j := by
    have := congrArg (fun z : TruncPoly p ((p - 1) / 2) =>
      z * mkT p ((p - 1) / 2) ((F_poly p).comp (C a * X))) hderiv_comp
    rw [← map_mul, ← map_mul] at this
    exact (mkT_eq_iff p ((p - 1) / 2) _ _).mp this j hj
  rw [hmul_eq, mul_assoc, ← mul_comp, coeff_C_mul, comp_C_mul_X_coeff]
  have hX' : (derivative (E_poly p) * F_poly p).coeff j =
      (X * derivative (E_poly p) * F_poly p).coeff (j + 1) := by
    rw [mul_assoc, coeff_X_mul]
  rw [hX', hX, coeff_sub, comp_neg_X_coeff, coeff_one, if_neg (by omega), sub_zero]
  simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole,
    eq_comm (a := j)]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hj), pow_succ']
  ring

end TruncPoly

/-! ## Step 3B: Cyclotomic ring `CycR p`, Gauss sum, and `F_coeff_n_eq_zero` -/

section CyclotomicAAC

open Polynomial

abbrev CycR (p : ℕ) := AdjoinRoot (cyclotomic p ℤ)

noncomputable def ζ (p : ℕ) : CycR p := AdjoinRoot.root (cyclotomic p ℤ)

noncomputable def zPow (p : ℕ) (a : ZMod p) : CycR p := ζ p ^ a.val

theorem eval₂_cyclotomic_ζ (p : ℕ) : eval₂ (Int.castRingHom (CycR p)) (ζ p) (cyclotomic p ℤ) = 0 :=
  AdjoinRoot.eval₂_root (cyclotomic p ℤ)

theorem cyc_sum_range_eq_zero (p : ℕ) [Fact p.Prime] :
    ∑ i ∈ Finset.range p, ζ p ^ i = 0 := by
  have h := congrArg (eval₂ (Int.castRingHom (CycR p)) (ζ p)) (cyclotomic_prime ℤ p)
  rw [eval₂_cyclotomic_ζ, eval₂_finsetSum] at h
  simpa [eval₂_X_pow] using h.symm

theorem zeta_pow_p (p : ℕ) [Fact p.Prime] : ζ p ^ p = 1 := by
  have h := congrArg (eval₂ (Int.castRingHom (CycR p)) (ζ p)) (cyclotomic_prime_mul_X_sub_one ℤ p)
  rw [eval₂_mul, eval₂_cyclotomic_ζ, zero_mul, eval₂_sub, eval₂_X_pow, eval₂_one] at h
  exact sub_eq_zero.mp h.symm

theorem zPow_zero (p : ℕ) [Fact p.Prime] : zPow p 0 = 1 := by simp [zPow]

theorem zPow_add (p : ℕ) [hp : Fact p.Prime] (a b : ZMod p) :
    zPow p (a + b) = zPow p a * zPow p b := by
  have hpos : 0 < p := hp.out.pos
  have hmod : (a + b).val ≡ a.val + b.val [MOD p] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ p
  have hdvd : (a.val + b.val) % p = (a + b).val := by simp [ZMod.val_add]
  dsimp [zPow]
  rw [← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  rw [← hdiv, hdvd, pow_add, pow_mul, zeta_pow_p, one_pow, one_mul]

theorem zPow_mul_nat (p : ℕ) [Fact p.Prime] (a : ZMod p) (k : ℕ) :
    zPow p a ^ k = zPow p ((k : ZMod p) * a) := by
  induction k with
  | zero => simp [zPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, zPow_add]

theorem sum_zPow_eq_zero (p : ℕ) [hp : Fact p.Prime] : ∑ a : ZMod p, zPow p a = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hbij : ∑ a : ZMod p, zPow p a = ∑ i ∈ Finset.range p, ζ p ^ i := by
    refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun a _ b _ hab => ZMod.val_injective p hab) ?_ (fun _ _ => rfl)
    intro i hi
    refine ⟨(i : ZMod p), Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [hbij, cyc_sum_range_eq_zero]

theorem sum_zPow_units (p : ℕ) [Fact p.Prime] : ∑ a : (ZMod p)ˣ, zPow p a = -1 := by
  have h := sum_zPow_eq_zero p
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), zPow_zero] at h
  have hbij : ∑ a ∈ Finset.univ.erase (0 : ZMod p), zPow p a = ∑ a : (ZMod p)ˣ, zPow p a := by
    refine (Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => (a : ZMod p))
      (fun a _ => Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
      (fun a _ b _ hab => Units.ext hab) ?_ (fun _ _ => rfl)).symm
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  rw [hbij] at h
  exact eq_neg_of_add_eq_zero_right h

noncomputable def cycBasis (p : ℕ) [hp : Fact p.Prime] : Module.Basis (Fin (p - 1)) ℤ (CycR p) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic p ℤ)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, Nat.totient_prime hp.out]))

theorem cycBasis_apply (p : ℕ) [hp : Fact p.Prime] (i : Fin (p - 1)) :
    cycBasis p i = ζ p ^ i.val := by
  simp only [cycBasis, Module.Basis.coe_reindex, Function.comp_apply]
  have h := (AdjoinRoot.powerBasis' (cyclotomic.monic p ℤ)).basis_eq_pow
    ⟨i.val, by rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, Nat.totient_prime hp.out]; exact i.isLt⟩
  simp [ζ, AdjoinRoot.powerBasis'_gen] at h ⊢

theorem cycR_smul_eq_zero {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) {x : CycR p}
    (hx : m • x = 0) : x = 0 := by
  let B := cycBasis p
  have hx' : ∀ i : Fin (p - 1), B.repr x i = 0 := by
    intro i
    have hi := congrArg (fun z : CycR p => B.repr z i) hx
    rw [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hm
  rw [← B.sum_repr x]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hx' i, zero_smul]

theorem zeta_p_sub_one_eq {p : ℕ} [hp : Fact p.Prime] :
    ζ p ^ (p - 1) = - ∑ i : Fin (p - 1), ζ p ^ i.val := by
  have h := cyc_sum_range_eq_zero p
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [hp1, Finset.sum_range_succ, ← hp1, ← Fin.sum_univ_eq_sum_range (fun i => ζ p ^ i)] at h
  exact eq_neg_of_add_eq_zero_right h

theorem zPow_linear_indep (p : ℕ) [hp : Fact p.Prime]
    (c : (ZMod p)ˣ → ℤ) (hc : ∑ a : (ZMod p)ˣ, c a • zPow p a = 0) :
    ∀ a : (ZMod p)ˣ, c a = 0 := by
  let B := cycBasis p
  have hp2 : 2 ≤ p := hp.out.two_le
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let a0 : (ZMod p)ˣ := Units.mk0 (-1 : ZMod p) hne
  have ha0_val : (a0 : ZMod p).val = p - 1 := by
    simp [a0, ZMod.neg_val, ZMod.val_one]
  have ha0_zpow : zPow p a0 = - ∑ i : Fin (p - 1), B i := by
    rw [zPow, ha0_val, zeta_p_sub_one_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (cycBasis_apply p i).symm
  have hval_pos : ∀ a : (ZMod p)ˣ, 0 < (a : ZMod p).val := fun a => by
    rw [Nat.pos_iff_ne_zero]
    intro hz
    exact a.ne_zero (ZMod.val_injective p (by simp at hz ⊢))
  have hval_lt : ∀ a : (ZMod p)ˣ, a ≠ a0 → (a : ZMod p).val < p - 1 := fun a ha => by
    have hlt := (a : ZMod p).val_lt
    have hne' : (a : ZMod p).val ≠ p - 1 := fun h =>
      ha (Units.ext (ZMod.val_injective p (by rw [ha0_val, h])))
    omega
  have hrepr : ∀ (i : Fin (p - 1)) (a : (ZMod p)ˣ),
      B.repr (zPow p a) i =
        if a = a0 then -1 else if (a : ZMod p).val = i.val then 1 else 0 := by
    intro i a
    by_cases ha : a = a0
    · subst ha
      rw [if_pos rfl, ha0_zpow, map_neg, map_sum, Finsupp.neg_apply, Finset.sum_apply']
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    · rw [if_neg ha]
      let j : Fin (p - 1) := ⟨(a : ZMod p).val, hval_lt a ha⟩
      have hj : zPow p a = B j := by rw [cycBasis_apply]; rfl
      rw [hj, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h1 : j = i <;> by_cases h2 : (a : ZMod p).val = i.val
      · simp [h1, h2]
      · exact absurd (congrArg Fin.val h1) h2
      · exact absurd (Fin.ext h2) h1
      · simp [h1, h2]
  have hc0 : c a0 = 0 := by
    let i0 : Fin (p - 1) := ⟨0, by omega⟩
    have h := congrArg (fun z : CycR p => B.repr z i0) hc
    rw [map_sum, map_zero, Finsupp.zero_apply, Finset.sum_apply'] at h
    have hterm : ∀ a : (ZMod p)ˣ, B.repr (c a • zPow p a) i0 = if a = a0 then -c a0 else 0 := by
      intro a
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr i0 a]
      by_cases ha : a = a0
      · subst ha; simp
      · have hne0 : (a : ZMod p).val ≠ 0 := (hval_pos a).ne'
        simp [ha, i0, hne0]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    omega
  intro a
  by_cases ha : a = a0
  · subst ha; exact hc0
  · let ia : Fin (p - 1) := ⟨(a : ZMod p).val, hval_lt a ha⟩
    have h := congrArg (fun z : CycR p => B.repr z ia) hc
    rw [map_sum, map_zero, Finsupp.zero_apply, Finset.sum_apply'] at h
    have hterm : ∀ b : (ZMod p)ˣ, B.repr (c b • zPow p b) ia = if b = a then c a else 0 := by
      intro b
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr ia b]
      by_cases hb0 : b = a0
      · subst hb0; simp [hc0, Ne.symm ha]
      · by_cases hba : b = a
        · subst hba; simp [hb0, ia]
        · have hne' : (b : ZMod p).val ≠ ia.val := fun hv =>
            hba (Units.ext (ZMod.val_injective p hv))
          simp [hb0, hba, hne']
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h

theorem zeta_sub_one_regular (p : ℕ) [hp : Fact p.Prime] {x : CycR p}
    (hx : (ζ p - 1) * x = 0) : x = 0 := by
  have hζx : ζ p * x = x := sub_eq_zero.mp (by rw [← sub_one_mul]; exact hx)
  have hpow : ∀ k : ℕ, ζ p ^ k * x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hζx, ih]
  have hsum : (p : ℤ) • x = (∑ k ∈ Finset.range p, ζ p ^ k) * x := by
    rw [Finset.sum_mul]
    simp only [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [zsmul_eq_mul, Int.cast_natCast]
  rw [cyc_sum_range_eq_zero, zero_mul] at hsum
  exact cycR_smul_eq_zero (Int.natCast_ne_zero.mpr hp.out.ne_zero) hsum

theorem zPow_span (p : ℕ) [hp : Fact p.Prime] (x : CycR p) :
    ∃ c : (ZMod p)ˣ → ℤ, x = ∑ a : (ZMod p)ˣ, c a • zPow p a := by
  let B := cycBasis p
  have hp2 : 2 ≤ p := hp.out.two_le
  let d : ℕ → ℤ := fun i => if hi : i < p - 1 then B.repr x ⟨i, hi⟩ else 0
  let c : (ZMod p)ˣ → ℤ := fun a =>
    if (a : ZMod p).val = p - 1 then -d 0 else d (a : ZMod p).val - d 0
  refine ⟨c, ?_⟩
  have h1 : ∑ a : (ZMod p)ˣ, c a • zPow p a =
      (∑ a : (ZMod p)ˣ, (if (a : ZMod p).val = p - 1 then 0 else d (a : ZMod p).val) • zPow p a) -
      d 0 • ∑ a : (ZMod p)ˣ, zPow p a := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [c]
    split_ifs <;> simp [sub_smul]
  rw [h1, sum_zPow_units, smul_neg, sub_neg_eq_add]
  have hrest : ∑ a : (ZMod p)ˣ,
      (if (a : ZMod p).val = p - 1 then 0 else d (a : ZMod p).val) • zPow p a =
      ∑ i ∈ Finset.Ico 1 (p - 1), d i • ζ p ^ i := by
    have ha0_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    let a0 : (ZMod p)ˣ := Units.mk0 (-1 : ZMod p) ha0_ne
    have ha0_val : (a0 : ZMod p).val = p - 1 := by simp [a0, ZMod.neg_val, ZMod.val_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0), if_pos ha0_val, zero_smul,
      zero_add]
    refine Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => (a : ZMod p).val) ?_ ?_ ?_ ?_
    · intro a ha
      have ha_ne : a ≠ a0 := (Finset.mem_erase.mp ha).1
      have hpos : 0 < (a : ZMod p).val := Nat.pos_of_ne_zero fun hz =>
        a.ne_zero (ZMod.val_injective p (by simp at hz ⊢))
      have hlt : (a : ZMod p).val < p - 1 := by
        have := (a : ZMod p).val_lt
        have : (a : ZMod p).val ≠ p - 1 := fun h =>
          ha_ne (Units.ext (ZMod.val_injective p (by rw [ha0_val, h])))
        omega
      exact Finset.mem_Ico.mpr ⟨hpos, hlt⟩
    · intro a _ b _ hab
      exact Units.ext (ZMod.val_injective p hab)
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hip⟩
      have hi0 : (i : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
        omega
      let a := Units.mk0 (i : ZMod p) hi0
      have hav : (a : ZMod p).val = i := by
        simp only [a, Units.val_mk0, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨a, Finset.mem_erase.mpr ⟨fun ha0 => by rw [ha0, ha0_val] at hav; omega,
        Finset.mem_univ _⟩, hav⟩
    · intro a ha
      have ha_ne : a ≠ a0 := (Finset.mem_erase.mp ha).1
      have hne' : (a : ZMod p).val ≠ p - 1 := fun h =>
        ha_ne (Units.ext (ZMod.val_injective p (by rw [ha0_val, h])))
      rw [if_neg hne', zPow]
  rw [hrest, ← B.sum_repr x]
  have hsplit : ∑ i : Fin (p - 1), B.repr x i • B i =
      d 0 • 1 + ∑ i ∈ Finset.Ico 1 (p - 1), d i • ζ p ^ i := by
    have h0 : ∀ i : Fin (p - 1), B.repr x i • B i = d i.val • ζ p ^ i.val := fun i => by
      dsimp [B, d]
      rw [if_pos i.isLt, cycBasis_apply]
    rw [Finset.sum_congr rfl fun i _ => h0 i,
      Fin.sum_univ_eq_sum_range (f := fun i => d i • ζ p ^ i),
      ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p - 1), Finset.range_one,
      Finset.sum_singleton, pow_zero]
  rw [add_comm]
  exact hsplit

noncomputable def QR (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun a => quadraticChar (ZMod p) a = 1

noncomputable def NQR (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun a => quadraticChar (ZMod p) a = -1

theorem mem_QR_or_NQR (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :
    quadraticChar (ZMod p) a = 1 ∨ quadraticChar (ZMod p) a = -1 :=
  quadraticChar_dichotomy a.ne_zero

theorem quadraticChar_units_sum_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) :
    ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_sum_zero (F := ZMod p) hchar
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    quadraticChar_zero, zero_add] at h
  have hbij : ∑ a ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) a =
      ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a := by
    refine (Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => (a : ZMod p))
      (fun a _ => Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
      (fun a _ b _ hab => Units.ext hab) ?_ (fun _ _ => rfl)).symm
    intro x hx
    exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  rwa [← hbij]

theorem QR_card_eq_NQR_card (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) :
    (QR p).card = (NQR p).card ∧ (QR p).card + (NQR p).card = p - 1 := by
  have hdisj : Disjoint (QR p) (NQR p) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [QR, Finset.mem_filter] at ha
    rw [NQR, Finset.mem_filter] at hb
    omega
  have hunion : QR p ∪ NQR p = Finset.univ := by
    ext a
    simp only [Finset.mem_union, QR, NQR, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact mem_QR_or_NQR p a
  have hsum : ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a = ((QR p).card : ℤ) - ((NQR p).card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ a ∈ QR p, quadraticChar (ZMod p) a = ((QR p).card : ℤ) := by
      rw [Finset.sum_congr rfl fun a ha => by simp only [QR, Finset.mem_filter] at ha; exact ha.2]
      simp
    have h2 : ∑ a ∈ NQR p, quadraticChar (ZMod p) a = -((NQR p).card : ℤ) := by
      rw [Finset.sum_congr rfl fun a ha => by simp only [NQR, Finset.mem_filter] at ha; exact ha.2]
      simp
    rw [h1, h2]; ring
  rw [quadraticChar_units_sum_zero p hp5] at hsum
  have htot : (QR p).card + (NQR p).card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card_units]
  omega

noncomputable def ω' (p : ℕ) [Fact p.Prime] : CycR p := - ∑ b ∈ NQR p, zPow p b

noncomputable def gaussSum (p : ℕ) [Fact p.Prime] : CycR p :=
  ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a • zPow p a

theorem two_smul_ω' (p : ℕ) [Fact p.Prime] :
    (2 : ℤ) • ω' p = 1 + gaussSum p := by
  have h1 : ∑ a : (ZMod p)ˣ, zPow p a = ∑ a ∈ QR p, zPow p a + ∑ b ∈ NQR p, zPow p b := by
    have hdisj : Disjoint (QR p) (NQR p) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [QR, Finset.mem_filter] at ha
      rw [NQR, Finset.mem_filter] at hb
      omega
    have hunion : QR p ∪ NQR p = Finset.univ := by
      ext a
      simp only [Finset.mem_union, QR, NQR, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact mem_QR_or_NQR p a
    rw [← hunion, Finset.sum_union hdisj]
  have h2 : gaussSum p = ∑ a ∈ QR p, zPow p a - ∑ b ∈ NQR p, zPow p b := by
    have hdisj : Disjoint (QR p) (NQR p) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [QR, Finset.mem_filter] at ha
      rw [NQR, Finset.mem_filter] at hb
      omega
    have hunion : QR p ∪ NQR p = Finset.univ := by
      ext a
      simp only [Finset.mem_union, QR, NQR, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact mem_QR_or_NQR p a
    rw [gaussSum, ← hunion, Finset.sum_union hdisj]
    have hq : ∑ a ∈ QR p, quadraticChar (ZMod p) a • zPow p a = ∑ a ∈ QR p, zPow p a :=
      Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2, one_smul]
    have hn : ∑ b ∈ NQR p, quadraticChar (ZMod p) b • zPow p b = - ∑ b ∈ NQR p, zPow p b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2, neg_one_smul]
    rw [hq, hn, sub_eq_add_neg]
  rw [sum_zPow_units] at h1
  rw [h2, ω', two_smul]
  linear_combination h1

theorem gaussSum_sq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1) :
    gaussSum p ^ 2 = (p : CycR p) := by
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero' (ZMod p)))).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card]; omega))
  rw [sq, gaussSum, Finset.sum_mul_sum]
  have hreindex : ∀ a : (ZMod p)ˣ,
      ∑ b : (ZMod p)ˣ, (quadraticChar (ZMod p) a • zPow p a) *
        (quadraticChar (ZMod p) b • zPow p b) =
      ∑ c : (ZMod p)ˣ, quadraticChar (ZMod p) c • zPow p ((a : ZMod p) * (1 + (c : ZMod p))) := by
    intro a
    refine Finset.sum_bij (fun b _ => a⁻¹ * b) (fun _ _ => Finset.mem_univ _)
      (fun b₁ _ b₂ _ h => mul_left_cancel h) ?_ ?_
    · intro c _; exact ⟨a * c, Finset.mem_univ _, by simp⟩
    · intro b _
      have hχ : quadraticChar (ZMod p) a * quadraticChar (ZMod p) b =
          quadraticChar (ZMod p) (a⁻¹ * b) := by
        rw [Units.val_inv_eq_inv_val, map_mul]
        have ha_inv : quadraticChar (ZMod p) (a : ZMod p)⁻¹ = quadraticChar (ZMod p) a := by
          have h1 : quadraticChar (ZMod p) (a : ZMod p)⁻¹ * quadraticChar (ZMod p) a = 1 := by
            rw [← map_mul, inv_mul_cancel₀ a.ne_zero, map_one]
          rcases mem_QR_or_NQR p a with h | h <;> rw [h] at h1 ⊢ <;> omega
        rw [ha_inv]
      rw [smul_mul_smul_comm, hχ, ← zPow_add, Units.val_mul, Units.val_inv_eq_inv_val]
      congr 2
      have ha_ne : (a : ZMod p) ≠ 0 := a.ne_zero
      field_simp [ha_ne]
  rw [Finset.sum_congr rfl fun a _ => hreindex a, Finset.sum_comm]
  have hinner : ∀ c : (ZMod p)ˣ,
      ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) c • zPow p ((a : ZMod p) * (1 + (c : ZMod p))) =
      if c = -1 then ((p - 1 : ℕ) : ℤ) • (1 : CycR p) else -(quadraticChar (ZMod p) c : ℤ) • (1 : CycR p) := by
    intro c
    rw [← Finset.smul_sum]
    by_cases hc : c = -1
    · subst hc
      simp only [↓reduceIte, Units.val_neg, Units.val_one, add_neg_cancel, mul_zero, zPow_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card_units, hneg1, one_smul, nsmul_eq_mul,
        zsmul_eq_mul, Int.cast_natCast]
    · rw [if_neg hc]
      have h1c : (1 + (c : ZMod p)) ≠ 0 := by
        intro h0
        apply hc
        ext
        exact eq_neg_of_add_eq_zero_right h0
      let u := Units.mk0 (1 + (c : ZMod p)) h1c
      have hperm : ∑ a : (ZMod p)ˣ, zPow p ((a : ZMod p) * (1 + (c : ZMod p))) =
          ∑ b : (ZMod p)ˣ, zPow p b := by
        refine Finset.sum_bij (fun a _ => a * u) (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => mul_right_cancel h) ?_ (fun _ _ => rfl)
        intro b _
        exact ⟨b * u⁻¹, Finset.mem_univ _, by simp⟩
      rw [hperm, sum_zPow_units, smul_neg, neg_smul]
  rw [Finset.sum_congr rfl fun c _ => hinner c]
  have hsum_c := quadraticChar_units_sum_zero p hp5
  have hneg1_unit : (-1 : (ZMod p)ˣ) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ hneg1_unit, if_pos rfl]
  have hrest : ∑ c ∈ Finset.univ.erase (-1 : (ZMod p)ˣ),
      (if c = -1 then ((p - 1 : ℕ) : ℤ) • (1 : CycR p) else -(quadraticChar (ZMod p) c : ℤ) • (1 : CycR p)) =
      ∑ c ∈ Finset.univ.erase (-1 : (ZMod p)ˣ), -(quadraticChar (ZMod p) c : ℤ) • (1 : CycR p) := by
    refine Finset.sum_congr rfl fun c hc => if_neg (Finset.mem_erase.mp hc).1
  rw [hrest, ← Finset.sum_smul, Finset.sum_neg_distrib]
  have hsum_erase : ∑ c ∈ Finset.univ.erase (-1 : (ZMod p)ˣ), quadraticChar (ZMod p) c = -1 := by
    rw [← Finset.add_sum_erase Finset.univ _ hneg1_unit, Units.val_neg, Units.val_one, hneg1] at hsum_c
    exact eq_neg_of_add_eq_zero_right hsum_c
  rw [hsum_erase, neg_neg, one_smul, zsmul_eq_mul, mul_one, Int.cast_natCast,
    Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  ring

theorem ω'_sq (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (W : ℤ) (hW : (p : ℤ) = 4 * W + 1) :
    ω' p ^ 2 = ω' p + (W : CycR p) := by
  have h4 : (4 : ℤ) • (ω' p ^ 2 - ω' p - (W : CycR p)) = 0 := by
    have h2 := two_smul_ω' p
    have hg := gaussSum_sq p hp5 hp4
    have hpW : (p : CycR p) = 4 * (W : CycR p) + 1 := by
      simpa using congrArg (Int.cast : ℤ → CycR p) hW
    have h4w : ((2 : ℤ) • ω' p) ^ 2 = (1 + gaussSum p) ^ 2 := by rw [h2]
    rw [zsmul_eq_mul, mul_pow] at h4w
    have hsq2 : ((2 : ℤ) : CycR p) ^ 2 = 4 := by norm_cast
    rw [hsq2, add_sq, one_pow, mul_one, hg, hpW] at h4w
    rw [zsmul_eq_mul]
    have h2' : ((2 : ℤ) : CycR p) * ω' p = 1 + gaussSum p := by simpa [zsmul_eq_mul] using h2
    linear_combination h4w - 2 * h2'
  have hsub := sub_eq_zero.mp (cycR_smul_eq_zero (m := 4) (by norm_num) h4)
  linear_combination hsub

noncomputable def embedOK (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (W : ℤ) (hW : (p : ℤ) = 4 * W + 1) : OK W →+* CycR p where
  toFun x := (x.a : CycR p) + (x.b : CycR p) * ω' p
  map_one' := by simp
  map_mul' x y := by
    simp only [OK.mul_a, OK.mul_b, Int.cast_add, Int.cast_mul]
    linear_combination -(x.b : CycR p) * (y.b : CycR p) * ω'_sq p hp5 hp4 W hW
  map_zero' := by simp
  map_add' x y := by simp only [OK.add_a, OK.add_b, Int.cast_add]; ring

theorem NQR_nonempty (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) : (NQR p).Nonempty := by
  have ⟨h1, h2⟩ := QR_card_eq_NQR_card p hp5
  rw [← Finset.card_pos]
  have hp5' := hp5
  omega

theorem embedOK_injective (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (W : ℤ) (hW : (p : ℤ) = 4 * W + 1) : Function.Injective (embedOK p hp5 hp4 W hW) := by
  intro x y hxy
  have hdiff : embedOK p hp5 hp4 W hW (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  set u := (x - y).a
  set v := (x - y).b
  have h2 : ((2 * u + v : ℤ) : CycR p) + (v : CycR p) * gaussSum p = 0 := by
    have h0 : ((2 : ℤ) : CycR p) * ((u : CycR p) + (v : CycR p) * ω' p) = 0 := by
      change ((2 : ℤ) : CycR p) * embedOK p hp5 hp4 W hW (x - y) = 0
      rw [hdiff, mul_zero]
    have hw : ((2 : ℤ) : CycR p) * ω' p = 1 + gaussSum p := by
      simpa [zsmul_eq_mul] using two_smul_ω' p
    push_cast
    linear_combination h0 - (v : CycR p) * hw
  have hsum : ∑ a : (ZMod p)ˣ,
      (-(2 * u + v) + v * quadraticChar (ZMod p) a) • zPow p a = 0 := by
    have h1 : (1 : CycR p) = - ∑ a : (ZMod p)ˣ, zPow p a := by rw [sum_zPow_units, neg_neg]
    calc ∑ a : (ZMod p)ˣ, (-(2 * u + v) + v * quadraticChar (ZMod p) a) • zPow p a
        = ∑ a : (ZMod p)ˣ, (-(2 * u + v) • zPow p a +
            v • (quadraticChar (ZMod p) a • zPow p a)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [add_smul, neg_smul, mul_smul]
      _ = -(2 * u + v) • ∑ a : (ZMod p)ˣ, zPow p a +
            v • ∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a • zPow p a := by
              rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = ((2 * u + v : ℤ) : CycR p) + (v : CycR p) * gaussSum p := by
              rw [sum_zPow_units, neg_smul, smul_neg, neg_neg, zsmul_eq_mul, mul_one,
                ← gaussSum, zsmul_eq_mul]
      _ = 0 := h2
  have hc := zPow_linear_indep p _ hsum
  have hc1 := hc 1
  simp only [Units.val_one, map_one, mul_one] at hc1
  obtain ⟨b0, hb0⟩ := NQR_nonempty p hp5
  have hcb := hc b0
  simp only [NQR, Finset.mem_filter] at hb0
  rw [hb0.2] at hcb
  have hv0 : v = 0 := by omega
  have hu0 : u = 0 := by omega
  have hxa : x.a = y.a := by dsimp [u] at hu0; omega
  have hxb : x.b = y.b := by dsimp [v] at hv0; omega
  exact OK.ext hxa hxb

noncomputable def σ (p : ℕ) [hp : Fact p.Prime] (r : (ZMod p)ˣ) : CycR p →+* CycR p :=
  AdjoinRoot.lift (Int.castRingHom (CycR p)) (zPow p r) (by
    have h := congrArg (eval₂ (Int.castRingHom (CycR p)) (zPow p r)) (cyclotomic_prime ℤ p)
    rw [eval₂_finsetSum] at h
    have hsum : ∑ i ∈ Finset.range p, eval₂ (Int.castRingHom (CycR p)) (zPow p r) (X ^ i) =
        ∑ a : ZMod p, zPow p a := by
      have : ∀ i ∈ Finset.range p,
          eval₂ (Int.castRingHom (CycR p)) (zPow p r) (X ^ i) = zPow p ((i : ZMod p) * r) := by
        intro i _
        rw [eval₂_X_pow, zPow_mul_nat]
      rw [Finset.sum_congr rfl this]
      have : NeZero p := ⟨hp.out.ne_zero⟩
      refine Finset.sum_bij (fun i _ => (i : ZMod p) * (r : ZMod p))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i hi j hj hij
        have hij' := mul_right_cancel₀ r.ne_zero hij
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        have := congrArg ZMod.val hij'
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
      · intro a _
        refine ⟨(a * (r⁻¹ : (ZMod p)ˣ)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [ZMod.natCast_zmod_val, mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ r.ne_zero,
          mul_one]
    rw [h, hsum, sum_zPow_eq_zero])

theorem σ_ζ (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ) : σ p r (ζ p) = zPow p r :=
  AdjoinRoot.lift_root _

theorem σ_zPow (p : ℕ) [Fact p.Prime] (r a : (ZMod p)ˣ) :
    σ p r (zPow p a) = zPow p (r * a) := by
  rw [zPow, map_pow, σ_ζ, zPow_mul_nat, ZMod.natCast_zmod_val, mul_comm]

theorem mem_range_embedOK_of_galois (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (W : ℤ) (hW : (p : ℤ) = 4 * W + 1) (x : CycR p)
    (hx : ∀ r ∈ QR p, σ p r x = x) :
    ∃ y : OK W, embedOK p hp5 hp4 W hW y = x := by
  obtain ⟨c, hc⟩ := zPow_span p x
  have hinv : ∀ r ∈ QR p, ∀ a : (ZMod p)ˣ, c (r⁻¹ * a) = c a := by
    intro r hr a
    have hrx := hx r hr
    rw [hc, map_sum] at hrx
    have hLHS : ∑ b : (ZMod p)ˣ, σ p r (c b • zPow p b) =
        ∑ b : (ZMod p)ˣ, c (r⁻¹ * b) • zPow p b := by
      refine Finset.sum_bij (fun b _ => r * b) (fun _ _ => Finset.mem_univ _)
        (fun b₁ _ b₂ _ h => mul_left_cancel h) (fun b _ => ⟨r⁻¹ * b, Finset.mem_univ _, by simp⟩)
        fun b _ => ?_
      rw [map_zsmul, σ_zPow]
      simp
    rw [hLHS, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hrx
    have hsub : ∑ b : (ZMod p)ˣ, (c (r⁻¹ * b) - c b) • zPow p b = 0 := by
      simpa [sub_smul] using hrx
    have hz := zPow_linear_indep p _ hsub a
    omega
  have hQR_const : ∀ a ∈ QR p, c a = c 1 := by
    intro a ha
    have hainv : a⁻¹ ∈ QR p := by
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Units.val_inv_eq_inv_val]
      have h1 : quadraticChar (ZMod p) (a : ZMod p)⁻¹ * quadraticChar (ZMod p) a = 1 := by
        rw [← map_mul, inv_mul_cancel₀ a.ne_zero, map_one]
      rw [ha, mul_one] at h1
      exact h1
    have h := hinv a⁻¹ hainv 1
    simpa using h
  obtain ⟨b0, hb0⟩ := NQR_nonempty p hp5
  have hNQR_const : ∀ b ∈ NQR p, c b = c b0 := by
    intro b hb
    have hprod : b0 * b⁻¹ ∈ QR p := by
      simp only [QR, NQR, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb0 ⊢
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val]
      have h1 : quadraticChar (ZMod p) (b : ZMod p)⁻¹ * quadraticChar (ZMod p) b = 1 := by
        rw [← map_mul, inv_mul_cancel₀ b.ne_zero, map_one]
      rw [hb] at h1
      have hbinv : quadraticChar (ZMod p) (b : ZMod p)⁻¹ = -1 := by omega
      rw [hb0, hbinv]; norm_num
    have h := hinv (b0 * b⁻¹) hprod b0
    simpa [mul_assoc] using h
  refine ⟨⟨-c 1, c 1 - c b0⟩, ?_⟩
  have hdisj : Disjoint (QR p) (NQR p) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [QR, Finset.mem_filter] at ha
    simp only [NQR, Finset.mem_filter] at hb
    omega
  have hunion : QR p ∪ NQR p = Finset.univ := by
    ext a
    simp only [Finset.mem_union, QR, NQR, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact mem_QR_or_NQR p a
  have hsum_QR : ∑ a ∈ QR p, zPow p a = -1 - ∑ b ∈ NQR p, zPow p b := by
    have h := sum_zPow_units p
    rw [← hunion, Finset.sum_union hdisj] at h
    linear_combination h
  rw [hc, ← hunion, Finset.sum_union hdisj]
  have h1 : ∑ a ∈ QR p, c a • zPow p a = c 1 • ∑ a ∈ QR p, zPow p a := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hQR_const a ha]
  have h2 : ∑ b ∈ NQR p, c b • zPow p b = c b0 • ∑ b ∈ NQR p, zPow p b := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hNQR_const b hb]
  rw [h1, h2, hsum_QR]
  change ((-c 1 : ℤ) : CycR p) + ((c 1 - c b0 : ℤ) : CycR p) * ω' p = _
  dsimp [ω']
  push_cast
  ring

noncomputable def cycU (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) : (CycR p)ˣ where
  val := ∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j
  inv := ∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j
  val_inv := by
    apply sub_eq_zero.mp
    apply zeta_sub_one_regular p
    have hv : (ζ p - 1) * ∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j = zPow p a - 1 := by
      rw [mul_comm, geom_sum_mul]; rfl
    have hi : (zPow p a - 1) * ∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j =
        ζ p - 1 := by
      rw [mul_comm, geom_sum_mul, zPow_mul_nat, ZMod.natCast_zmod_val, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ a.ne_zero, zPow, ZMod.val_one, pow_one]
    calc (ζ p - 1) *
          ((∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j) *
            (∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j) - 1)
        = ((ζ p - 1) * ∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j) *
            (∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j) - (ζ p - 1) := by
            ring
      _ = (ζ p - 1) - (ζ p - 1) := by rw [hv, hi]
      _ = 0 := sub_self _
  inv_val := by
    rw [mul_comm]
    apply sub_eq_zero.mp
    apply zeta_sub_one_regular p
    have hv : (ζ p - 1) * ∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j = zPow p a - 1 := by
      rw [mul_comm, geom_sum_mul]; rfl
    have hi : (zPow p a - 1) * ∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j =
        ζ p - 1 := by
      rw [mul_comm, geom_sum_mul, zPow_mul_nat, ZMod.natCast_zmod_val, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ a.ne_zero, zPow, ZMod.val_one, pow_one]
    calc (ζ p - 1) *
          ((∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j) *
            (∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j) - 1)
        = ((ζ p - 1) * ∑ j ∈ Finset.range (a : ZMod p).val, ζ p ^ j) *
            (∑ j ∈ Finset.range ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val, zPow p a ^ j) - (ζ p - 1) := by
            ring
      _ = (ζ p - 1) - (ζ p - 1) := by rw [hv, hi]
      _ = 0 := sub_self _

theorem σ_cycU (p : ℕ) [Fact p.Prime] (r a : (ZMod p)ˣ) :
    σ p r (cycU p a).val * (cycU p r).val = (cycU p (r * a)).val := by
  apply sub_eq_zero.mp
  apply zeta_sub_one_regular p
  have h1 : (ζ p - 1) * (cycU p r).val = zPow p r - 1 := by
    dsimp [cycU]; rw [mul_comm, geom_sum_mul]; rfl
  have h2 : (ζ p - 1) * (cycU p (r * a)).val = zPow p (r * a) - 1 := by
    dsimp [cycU]; rw [mul_comm, geom_sum_mul]; rfl
  have h3 : (zPow p r - 1) * σ p r (cycU p a).val = zPow p (r * a) - 1 := by
    have ha : (ζ p - 1) * (cycU p a).val = zPow p a - 1 := by
      dsimp [cycU]; rw [mul_comm, geom_sum_mul]; rfl
    have hmap := congrArg (σ p r) ha
    rw [map_mul, map_sub, map_one, σ_ζ, map_sub, map_one, σ_zPow] at hmap
    exact hmap
  calc (ζ p - 1) * (σ p r (cycU p a).val * (cycU p r).val - (cycU p (r * a)).val)
      = ((ζ p - 1) * (cycU p r).val) * σ p r (cycU p a).val - (ζ p - 1) * (cycU p (r * a)).val := by
          ring
    _ = 0 := by rw [h1, h3, h2, sub_self]

noncomputable def η_cyc (p : ℕ) [Fact p.Prime] : (CycR p)ˣ :=
  (∏ a ∈ QR p, cycU p a) * (∏ b ∈ NQR p, cycU p b)⁻¹

theorem σ_η_cyc (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (r : (ZMod p)ˣ) (hr : r ∈ QR p) :
    σ p r (η_cyc p).val = (η_cyc p).val := by
  have hr_χ : quadraticChar (ZMod p) r = 1 := (Finset.mem_filter.mp hr).2
  let P_QR := ∏ a ∈ QR p, cycU p a
  let P_NQR := ∏ b ∈ NQR p, cycU p b
  have hQR_prod : σ p r P_QR.val * (cycU p r).val ^ (QR p).card = P_QR.val := by
    dsimp [P_QR]
    rw [Units.coe_prod, map_prod]
    have hmul : (∏ a ∈ QR p, σ p r (cycU p a).val) * (cycU p r).val ^ (QR p).card =
        ∏ a ∈ QR p, (σ p r (cycU p a).val * (cycU p r).val) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hmul, Finset.prod_congr rfl fun a _ => σ_cycU p r a]
    refine Finset.prod_bij (fun a _ => r * a) ?_ (fun a₁ _ a₂ _ h => mul_left_cancel h) ?_
      (fun _ _ => rfl)
    · intro a ha
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Units.val_mul, map_mul, hr_χ, ha, mul_one]
    · intro b hb
      refine ⟨r⁻¹ * b, ?_, by simp⟩
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul]
      have hrinv : quadraticChar (ZMod p) (r : ZMod p)⁻¹ = 1 := by
        have h1 : quadraticChar (ZMod p) (r : ZMod p)⁻¹ * quadraticChar (ZMod p) r = 1 := by
          rw [← map_mul, inv_mul_cancel₀ r.ne_zero, map_one]
        rwa [hr_χ, mul_one] at h1
      rw [hrinv, hb, mul_one]
  have hNQR_prod : σ p r P_NQR.val * (cycU p r).val ^ (NQR p).card = P_NQR.val := by
    dsimp [P_NQR]
    rw [Units.coe_prod, map_prod]
    have hmul : (∏ b ∈ NQR p, σ p r (cycU p b).val) * (cycU p r).val ^ (NQR p).card =
        ∏ b ∈ NQR p, (σ p r (cycU p b).val * (cycU p r).val) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hmul, Finset.prod_congr rfl fun b _ => σ_cycU p r b]
    refine Finset.prod_bij (fun b _ => r * b) ?_ (fun b₁ _ b₂ _ h => mul_left_cancel h) ?_
      (fun _ _ => rfl)
    · intro b hb
      simp only [NQR, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [Units.val_mul, map_mul, hr_χ, hb, one_mul]
    · intro c hc
      refine ⟨r⁻¹ * c, ?_, by simp⟩
      simp only [NQR, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul]
      have hrinv : quadraticChar (ZMod p) (r : ZMod p)⁻¹ = 1 := by
        have h1 : quadraticChar (ZMod p) (r : ZMod p)⁻¹ * quadraticChar (ZMod p) r = 1 := by
          rw [← map_mul, inv_mul_cancel₀ r.ne_zero, map_one]
        rwa [hr_χ, mul_one] at h1
      rw [hrinv, hc, one_mul]
  have hcard : (QR p).card = (NQR p).card := (QR_card_eq_NQR_card p hp5).1
  rw [hcard] at hQR_prod
  have hη_eq : P_QR.val = (η_cyc p).val * P_NQR.val := by
    rw [← Units.val_mul]
    congr 1
    dsimp [η_cyc, P_QR, P_NQR]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hmap := congrArg (σ p r) hη_eq
  rw [map_mul] at hmap
  have hcancel : σ p r (η_cyc p).val * P_NQR.val = (η_cyc p).val * P_NQR.val := by
    calc σ p r (η_cyc p).val * P_NQR.val
        = σ p r (η_cyc p).val * (σ p r P_NQR.val * (cycU p r).val ^ (NQR p).card) := by
            rw [hNQR_prod]
      _ = (σ p r (η_cyc p).val * σ p r P_NQR.val) * (cycU p r).val ^ (NQR p).card := by ring
      _ = σ p r P_QR.val * (cycU p r).val ^ (NQR p).card := by rw [← hmap]
      _ = P_QR.val := hQR_prod
      _ = (η_cyc p).val * P_NQR.val := hη_eq
  have := congrArg (· * P_NQR⁻¹.val) hcancel
  simpa [mul_assoc, ← Units.val_mul] using this

theorem η_cyc_in_OK (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (W : ℤ) (hW : (p : ℤ) = 4 * W + 1) :
    ∃ x : (OK W)ˣ, embedOK p hp5 hp4 W hW x.val = (η_cyc p).val := by
  obtain ⟨xv, hxv⟩ := mem_range_embedOK_of_galois p hp5 hp4 W hW (η_cyc p).val
    (fun r hr => σ_η_cyc p hp5 r hr)
  obtain ⟨xi, hxi⟩ := mem_range_embedOK_of_galois p hp5 hp4 W hW (η_cyc p)⁻¹.val (fun r hr => by
    have hmul : σ p r (η_cyc p).val * σ p r (η_cyc p)⁻¹.val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [σ_η_cyc p hp5 r hr] at hmul
    have := congrArg ((η_cyc p)⁻¹.val * ·) hmul
    simpa [mul_assoc, ← Units.val_mul] using this)
  have hinj := embedOK_injective p hp5 hp4 W hW
  have h1 : xv * xi = 1 := hinj (by rw [map_mul, hxv, hxi, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, map_one])
  have h2 : xi * xv = 1 := hinj (by rw [map_mul, hxi, hxv, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, map_one])
  exact ⟨⟨xv, xi, h1, h2⟩, hxv⟩

theorem cyclotomic_mod_p (p : ℕ) [hp : Fact p.Prime] :
    (cyclotomic p ℤ).map (Int.castRingHom (ZMod p)) = (X - 1) ^ (p - 1) := by
  have h1 : (cyclotomic p (ZMod p)) * (X - 1) = X ^ p - 1 := cyclotomic_prime_mul_X_sub_one _ p
  have h2 : (X - 1 : (ZMod p)[X]) ^ p = X ^ p - 1 := by
    rw [sub_pow_char]
    simp
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  have h3 : (X - 1 : (ZMod p)[X]) ^ (p - 1) * (X - 1) = X ^ p - 1 := by
    rw [← pow_succ, ← hp1, h2]
  have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
  have h4 := mul_right_cancel₀ hne (h1.trans h3.symm)
  simpa [map_cyclotomic] using h4

noncomputable def cycHom (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) :
    CycR p →+* TruncPoly p ((p - 1) / 2 + 2) :=
  AdjoinRoot.lift (Int.castRingHom (TruncPoly p ((p - 1) / 2 + 2)))
    (mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1)) (by
      have hmap : eval₂ (Int.castRingHom (TruncPoly p ((p - 1) / 2 + 2)))
          (mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1)) (cyclotomic p ℤ) =
          eval₂ (algebraMap (ZMod p) (TruncPoly p ((p - 1) / 2 + 2)))
            (mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1))
            ((cyclotomic p ℤ).map (Int.castRingHom (ZMod p))) := by
        rw [eval₂_map]
        rfl
      rw [hmap, cyclotomic_mod_p, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one]
      have hsub := expP_sub_one p 1
      rw [E_scale_one, C_1, one_mul, map_sub, map_one] at hsub
      rw [hsub, map_mul, mul_pow, ← map_pow, show mkT p ((p - 1) / 2 + 2) (X ^ (p - 1)) = 0 by
        rw [← map_zero (mkT p ((p - 1) / 2 + 2)), mkT_eq_iff]
        intro k hk
        rw [coeff_X_pow, coeff_zero, if_neg (by omega)], zero_mul])

theorem cycHom_ζ (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) :
    cycHom p hp5 (ζ p) = mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) 1) :=
  AdjoinRoot.lift_root _

theorem cycHom_zPow (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (a : ZMod p) :
    cycHom p hp5 (zPow p a) = mkT p ((p - 1) / 2 + 2) (expP p ((p - 1) / 2 + 2) a) := by
  rw [zPow, map_pow, cycHom_ζ, expP_pow p ((p - 1) / 2 + 2) (by omega), ZMod.natCast_zmod_val]

theorem F_coeff_n_eq_zero (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (hOK : ∀ u : (OK ((p - 1 : ℤ) / 4))ˣ, (p : ℤ) ∣ u.val.b) :
    (F_poly p).coeff ((p - 1) / 2) = 0 := by
  set n := (p - 1) / 2
  have hn_even : n % 2 = 0 := by omega
  have hn3 : 3 ≤ n := by omega
  have hW : (p : ℤ) = 4 * ((p - 1 : ℤ) / 4) + 1 := by omega
  obtain ⟨x, hx⟩ := η_cyc_in_OK p hp5 hp4 ((p - 1 : ℤ) / 4) hW
  have hxb := hOK x
  let φ₁ : CycR p →+* TruncPoly p (n + 1) := (projT p (n + 1)).comp (cycHom p hp5)
  have hη_const : φ₁ (η_cyc p).val = mkT p (n + 1) (C (x.val.a : ZMod p)) := by
    have hx_cyc : (η_cyc p).val = (x.val.a : CycR p) + (x.val.b : CycR p) * ω' p := hx.symm
    have hp_zero : φ₁ (p : CycR p) = 0 := by
      rw [map_natCast]
      change mkT p (n + 1) (p : (ZMod p)[X]) = 0
      rw [← map_natCast C, ZMod.natCast_self, map_zero, map_zero]
    rcases hxb with ⟨q, hq⟩
    rw [hx_cyc, map_add, map_mul, map_intCast, hq, Int.cast_mul, map_mul, map_intCast]
    have hp0 : ((p : ℤ) : TruncPoly p (n + 1)) = 0 := by
      have : ((p : ℤ) : CycR p) = (p : CycR p) := Int.cast_natCast p
      rw [← map_intCast φ₁, this, hp_zero]
    rw [hp0, zero_mul, zero_mul, add_zero]
    rw [← map_intCast ((mkT p (n + 1)).comp C)]
    rfl
  have hlog_zero : logDeriv (Units.map φ₁.toMonoidHom (η_cyc p)) = 0 :=
    logDeriv_C _ (x.val.a : ZMod p) hη_const
  have hE_unit : IsUnit (mkT p (n + 1) (E_poly p)) := by
    refine ⟨⟨mkT p (n + 1) (E_poly p), mkT p (n + 1) (F_poly p), ?_, ?_⟩, rfl⟩
    · rw [← map_mul, ← map_one (mkT p (n + 1)), mkT_eq_iff]
      intro k hk; exact E_poly_mul_F_poly p k (by omega) |>.trans coeff_one.symm
    · rw [← map_mul, mul_comm, ← map_one (mkT p (n + 1)), mkT_eq_iff]
      intro k hk; exact E_poly_mul_F_poly p k (by omega) |>.trans coeff_one.symm
  obtain ⟨uE, huE⟩ := hE_unit
  have hφ₁_u : ∀ a : (ZMod p)ˣ,
      ∃ (ua : (TruncPoly p (n + 1))ˣ) (ca : (TruncPoly p (n + 1))ˣ),
        ca.val = mkT p (n + 1) (C (a : ZMod p)) ∧
        ua.val = mkT p (n + 1) (E_scale p (a : ZMod p)) ∧
        Units.map φ₁.toMonoidHom (cycU p a) = ca * ua * uE⁻¹ := by
    intro a
    have hrel : (ζ p - 1) * (cycU p a).val = zPow p a - 1 := by
      dsimp [cycU]; rw [mul_comm, geom_sum_mul]; rfl
    have hmap := congrArg (cycHom p hp5) hrel
    rw [map_mul, map_sub, map_one, cycHom_ζ, map_sub, map_one, cycHom_zPow] at hmap
    have h1 := expP_sub_one p 1
    rw [E_scale_one, C_1, one_mul] at h1
    have h2 := expP_sub_one p (a : ZMod p)
    rw [← map_one (mkT p ((p - 1) / 2 + 2)), ← map_sub, h1, ← map_sub, h2] at hmap
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (cycHom p hp5 (cycU p a).val)
    change mkT p (n + 2) Q = cycHom p hp5 (cycU p a).val at hQ
    have hQ_proj : φ₁ (cycU p a).val = mkT p (n + 1) Q := by
      dsimp [φ₁]
      rw [← hQ]
      exact projT_mkT p (n + 1) Q
    have hcancelX : mkT p (n + 1) (E_poly p) * φ₁ (cycU p a).val =
        mkT p (n + 1) (C (a : ZMod p) * E_scale p (a : ZMod p)) := by
      rw [hQ_proj, ← map_mul, mkT_eq_iff]
      intro j hj
      have hmap' : mkT p (n + 2) (X * (E_poly p * Q)) =
          mkT p (n + 2) (X * (C (a : ZMod p) * E_scale p (a : ZMod p))) := by
        dsimp [n] at hQ ⊢
        rw [← mul_assoc X, map_mul, hQ, hmap, ← mul_assoc, mul_comm (C (a : ZMod p)) X, mul_assoc]
      have hj1 := (mkT_eq_iff p (n + 2) _ _).mp hmap' (j + 1) (by omega)
      simpa [coeff_X_mul] using hj1
    let cU : (TruncPoly p (n + 1))ˣ :=
      Units.map (mkT p (n + 1)).toMonoidHom (Units.map C.toMonoidHom (Units.mk0 (a : ZMod p) a.ne_zero))
    have hcU_val : cU.val = mkT p (n + 1) (C (a : ZMod p)) := by simp [cU]
    let ua : (TruncPoly p (n + 1))ˣ := cU⁻¹ * Units.map φ₁.toMonoidHom (cycU p a) * uE
    have hua_val : ua.val = mkT p (n + 1) (E_scale p (a : ZMod p)) := by
      simp only [ua, Units.val_mul, Units.coe_map, huE]
      calc cU⁻¹.val * φ₁ (cycU p a).val * mkT p (n + 1) (E_poly p)
          = cU⁻¹.val * (mkT p (n + 1) (E_poly p) * φ₁ (cycU p a).val) := by ring
        _ = cU⁻¹.val * (cU.val * mkT p (n + 1) (E_scale p (a : ZMod p))) := by
              rw [hcancelX, map_mul, hcU_val]
        _ = (cU⁻¹.val * cU.val) * mkT p (n + 1) (E_scale p (a : ZMod p)) := by ring
        _ = mkT p (n + 1) (E_scale p (a : ZMod p)) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    refine ⟨ua, cU, hcU_val, hua_val, ?_⟩
    dsimp [ua]
    rw [mul_assoc cU, mul_assoc (cU⁻¹ * _), mul_inv_cancel, mul_one, mul_inv_cancel_left]
  choose ua ca hca_val hua_val hua_eq using hφ₁_u
  have hlog_sum : 0 = (∑ a ∈ QR p, logDeriv (ua a)) - ∑ b ∈ NQR p, logDeriv (ua b) := by
    rw [← hlog_zero]
    have hη_map : Units.map φ₁.toMonoidHom (η_cyc p) =
        (∏ a ∈ QR p, Units.map φ₁.toMonoidHom (cycU p a)) *
          (∏ b ∈ NQR p, Units.map φ₁.toMonoidHom (cycU p b))⁻¹ := by
      dsimp [η_cyc]; simp [map_prod]
    rw [hη_map, logDeriv_mul, logDeriv_inv, logDeriv_prod, logDeriv_prod]
    have hterm_log : ∀ a : (ZMod p)ˣ,
        logDeriv (Units.map φ₁.toMonoidHom (cycU p a)) = logDeriv (ua a) - logDeriv uE := by
      intro a
      rw [hua_eq a, logDeriv_mul, logDeriv_mul, logDeriv_inv,
        logDeriv_C _ (a : ZMod p) (hca_val a), zero_add, sub_eq_add_neg]
    rw [Finset.sum_congr rfl fun a _ => hterm_log a,
      Finset.sum_congr rfl fun b _ => hterm_log b,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      (QR_card_eq_NQR_card p hp5).1]
    ring
  have hcoeff : (∑ a ∈ QR p, ((-1 : ZMod p) ^ n * (F_poly p).coeff n * (a : ZMod p) ^ n)) -
      (∑ b ∈ NQR p, ((-1 : ZMod p) ^ n * (F_poly p).coeff n * (b : ZMod p) ^ n)) = 0 := by
    have hsum_mkT : (mkT p n 0 : TruncPoly p n) =
        mkT p n ((∑ a ∈ QR p, ∑ j ∈ Finset.range n,
          ((-1 : ZMod p) ^ (j + 1) * (F_poly p).coeff (j + 1) * (a : ZMod p) ^ (j + 1)) • X ^ j) -
          (∑ b ∈ NQR p, ∑ j ∈ Finset.range n,
          ((-1 : ZMod p) ^ (j + 1) * (F_poly p).coeff (j + 1) * (b : ZMod p) ^ (j + 1)) • X ^ j)) := by
      rw [map_zero, hlog_sum, map_sub, map_sum, map_sum]
      dsimp [n]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => logDeriv_E_scale p hp5 a (ua a) (hua_val a)
    have hnm1 := (mkT_eq_iff p n _ _).mp hsum_mkT (n - 1) (by omega)
    rw [coeff_zero, coeff_sub, finsetSum_coeff, finsetSum_coeff] at hnm1
    simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_boole,
      eq_comm (a := n - 1), Finset.sum_ite_eq', Finset.mem_range.mpr (by omega : n - 1 < n),
      ↓reduceIte, show n - 1 + 1 = n by omega] at hnm1
    exact hnm1.symm
  have hdiv2 : p / 2 = n := by dsimp [n]; omega
  have hQR_pow : ∀ a ∈ QR p, (a : ZMod p) ^ n = 1 := fun a ha => by
    have hsq : IsSquare (a : ZMod p) :=
      (quadraticChar_one_iff_isSquare a.ne_zero).mp (Finset.mem_filter.mp ha).2
    rw [← hdiv2]
    exact (ZMod.euler_criterion p a.ne_zero).mp hsq
  have hNQR_pow : ∀ b ∈ NQR p, (b : ZMod p) ^ n = -1 := fun b hb => by
    have hnsq : ¬ IsSquare (b : ZMod p) :=
      quadraticChar_neg_one_iff_not_isSquare.mp (Finset.mem_filter.mp hb).2
    rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) b.ne_zero with h1 | hm1
    · exact absurd ((ZMod.euler_criterion p b.ne_zero).mpr h1) hnsq
    · rwa [← hdiv2]
  have hfactor : (-1 : ZMod p) ^ n * (F_poly p).coeff n *
      (((QR p).card : ZMod p) + ((NQR p).card : ZMod p)) = 0 := by
    have h1 : ∑ a ∈ QR p, (-1 : ZMod p) ^ n * (F_poly p).coeff n * (a : ZMod p) ^ n =
        (-1 : ZMod p) ^ n * (F_poly p).coeff n * ((QR p).card : ZMod p) := by
      rw [Finset.sum_congr rfl fun a ha => by rw [hQR_pow a ha, mul_one]]
      simp [mul_comm]
    have h2 : ∑ b ∈ NQR p, (-1 : ZMod p) ^ n * (F_poly p).coeff n * (b : ZMod p) ^ n =
        -((-1 : ZMod p) ^ n * (F_poly p).coeff n * ((NQR p).card : ZMod p)) := by
      rw [Finset.sum_congr rfl fun b hb => by rw [hNQR_pow b hb, mul_neg, mul_one]]
      rw [Finset.sum_neg_distrib]
      simp [mul_comm]
    rw [h1, h2] at hcoeff
    linear_combination hcoeff
  have hcard_sum : ((QR p).card : ZMod p) + ((NQR p).card : ZMod p) = -1 := by
    have htot := (QR_card_eq_NQR_card p hp5).2
    have hcast : (((QR p).card + (NQR p).card : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
      congrArg Nat.cast htot
    rw [← Nat.cast_add, hcast, Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, zero_sub,
      Nat.cast_one]
  rw [hcard_sum] at hfactor
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hpow_ne : (-1 : ZMod p) ^ n ≠ 0 := pow_ne_zero n hneg1_ne
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hneg1_ne)).resolve_left hpow_ne

end CyclotomicAAC

/-! ## Step 4A: Cauchy-Binet, 2-missing Vandermonde, and reduction of `D p 1` -/

section HangLiu

open Polynomial Matrix Equiv

theorem det_mul_rect {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).det = ∑ s : {S : Finset (Fin m) // S.card = n},
      (A.submatrix id (s.1.orderEmbOfFin s.2)).det *
      (B.submatrix (s.1.orderEmbOfFin s.2) id).det := by
  have hexp : (A * B).det =
      ∑ f : Fin n → Fin m, ∑ σ : Perm (Fin n),
        (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (f i) * B (f i) i := by
    simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ, zsmul_eq_mul]
    rw [Finset.sum_comm]
  have hkill : ∀ f : Fin n → Fin m, ¬ Function.Injective f →
      (∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (f i) * B (f i) i) = 0 := by
    intro f hf
    unfold Function.Injective at hf
    push Not at hf
    rcases hf with ⟨i, j, hfij, hij⟩
    refine Finset.sum_involution (fun σ _ => σ * swap i j) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun σ _ => mul_swap_involutive i j σ)
    · intro σ _
      have hprodA : (∏ x : Fin n, A (σ x) (f x)) = ∏ x : Fin n, A ((σ * swap i j) x) (f x) := by
        refine Fintype.prod_equiv (swap i j) _ _ fun x => ?_
        simp only [Perm.coe_mul, Function.comp_apply]
        by_cases hxi : x = i
        · subst hxi; simp [hfij]
        · by_cases hxj : x = j
          · subst hxj; simp [hfij]
          · simp [swap_apply_of_ne_of_ne hxi hxj]
      have hprodB : (∏ x : Fin n, B (f x) x) = ∏ x : Fin n, B (f x) x := rfl
      simp only [Finset.prod_mul_distrib] at hprodA ⊢
      rw [← hprodA, Perm.sign_mul, Perm.sign_swap hij]
      simp only [Units.val_mul, Int.cast_mul, zsmul_eq_mul, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
      ring
    · intro σ _ _
      exact (not_congr mul_swap_eq_iff).mpr hij
  rw [hexp]
  have hfilt : (∑ f : Fin n → Fin m,
        ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (f i) * B (f i) i) =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop),
        ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (f i) * B (f i) i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_).symm
    rw [Finset.mem_filter] at hf
    exact hkill f (fun h => hf ⟨Finset.mem_univ _, h⟩)
  rw [hfilt]
  have hbij : (∑ f ∈ Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop),
        ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (f i) * B (f i) i) =
      ∑ p : {S : Finset (Fin m) // S.card = n} × Perm (Fin n),
        ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) •
          ∏ i : Fin n, A (σ i) (p.1.1.orderEmbOfFin p.1.2 (p.2 i)) *
            B (p.1.1.orderEmbOfFin p.1.2 (p.2 i)) i := by
    refine (Finset.sum_bij
      (fun (p : {S : Finset (Fin m) // S.card = n} × Perm (Fin n)) _ =>
        ((p.1.1.orderEmbOfFin p.1.2 ∘ p.2 : Fin n → Fin m)))
      ?_ ?_ ?_ ?_).symm
    · intro p _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩
    · intro p₁ _ p₂ _ hp
      have hrange : p₁.1.1 = p₂.1.1 := by
        have himg : Finset.univ.image (p₁.1.1.orderEmbOfFin p₁.1.2 ∘ p₁.2) =
            Finset.univ.image (p₂.1.1.orderEmbOfFin p₂.1.2 ∘ p₂.2) := by rw [hp]
        have himg1 : Finset.univ.image (p₁.1.1.orderEmbOfFin p₁.1.2 ∘ p₁.2) = p₁.1.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem p₁.1.1 p₁.1.2 (p₁.2 i)
          · intro hx
            have hx' : x ∈ Set.range (p₁.1.1.orderEmbOfFin p₁.1.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨j, hj⟩ := hx'
            exact ⟨p₁.2.symm j, by simp [hj]⟩
        have himg2 : Finset.univ.image (p₂.1.1.orderEmbOfFin p₂.1.2 ∘ p₂.2) = p₂.1.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem p₂.1.1 p₂.1.2 (p₂.2 i)
          · intro hx
            have hx' : x ∈ Set.range (p₂.1.1.orderEmbOfFin p₂.1.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨j, hj⟩ := hx'
            exact ⟨p₂.2.symm j, by simp [hj]⟩
        rw [himg1, himg2] at himg
        exact himg
      have h1 : p₁.1 = p₂.1 := Subtype.ext hrange
      cases p₁ with | mk s₁ τ₁ =>
      cases p₂ with | mk s₂ τ₂ =>
      simp only at h1
      subst h1
      congr 1
      exact Equiv.ext fun i => (s₁.1.orderEmbOfFin s₁.2).injective (congrFun hp i)
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hf_inj := hf.2
      let S := Finset.univ.image f
      have hS : S.card = n := (Finset.card_image_of_injective _ hf_inj).trans (Fintype.card_fin n)
      let e := S.orderEmbOfFin hS
      have hmem : ∀ i : Fin n, ∃ j : Fin n, e j = f i := fun i => by
        have hx : f i ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        exact hx
      choose τ_fun hτ_fun using hmem
      have hτ_inj : Function.Injective τ_fun := fun i₁ i₂ h =>
        hf_inj (by rw [← hτ_fun i₁, ← hτ_fun i₂, h])
      let τ : Perm (Fin n) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨(⟨S, hS⟩, τ), Finset.mem_univ _, ?_⟩
      funext i
      exact hτ_fun i
    · intro p _; rfl
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  let e := s.1.orderEmbOfFin s.2
  have hinner : ∀ τ : Perm (Fin n),
      (∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) (e (τ i)) * B (e (τ i)) i) =
      ((Perm.sign τ : ℤ) • ∏ i : Fin n, B (e (τ i)) i) *
        (A.submatrix id e).det := by
    intro τ
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    simp only [Equiv.coe_mulRight, Perm.coe_mul, Function.comp_apply, Perm.sign_mul,
      Units.val_mul, Int.cast_mul, zsmul_eq_mul]
    rw [det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hA : (∏ i : Fin n, A (σ (τ i)) (e (τ i)) * B (e (τ i)) i) =
        (∏ j : Fin n, A (σ j) (e j)) * ∏ i : Fin n, B (e (τ i)) i := by
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv τ _ _ fun _ => rfl
    rw [hA]
    simp only [submatrix_apply, id_eq]
    ring
  rw [Finset.sum_congr rfl fun τ _ => hinner τ, ← Finset.sum_mul, mul_comm]
  congr 1
  rw [det_apply']
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [submatrix_apply, e]

def omitTwoSet {n : ℕ} (a b : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  (Finset.univ.erase b).erase a

theorem omitTwoSet_card {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    (omitTwoSet a b).card = n := by
  dsimp [omitTwoSet]
  have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fin]
  omega

noncomputable def omitTwoEmb {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    Fin n ↪o Fin (n + 2) :=
  (omitTwoSet a b).orderEmbOfFin (omitTwoSet_card hab)

def bubbleLastAux : ∀ (m d : ℕ) (k : Fin (m + 1)), k.val + d = m → Perm (Fin (m + 1))
  | _, 0, _, _ => 1
  | m, d + 1, k, h =>
    let k' : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    swap k k' * bubbleLastAux m d k' (by simp [k']; omega)

theorem bubbleLastAux_last : ∀ (m d : ℕ) (k : Fin (m + 1)) (h : k.val + d = m),
    bubbleLastAux m d k h (Fin.last m) = k
  | m, 0, k, h => by
    have hk : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    simp [bubbleLastAux, hk]
  | m, d + 1, k, h => by
    let k' : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    have ih := bubbleLastAux_last m d k' (by simp [k']; omega)
    dsimp [bubbleLastAux]
    rw [ih, swap_apply_right]

theorem bubbleLastAux_castSucc : ∀ (m d : ℕ) (k : Fin (m + 1)) (h : k.val + d = m) (i : Fin m),
    bubbleLastAux m d k h i.castSucc = k.succAbove i
  | m, 0, k, h, i => by
    have hk : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hk
    simp [bubbleLastAux, Fin.succAbove_last]
  | m, d + 1, k, h, i => by
    let k' : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    have ih := bubbleLastAux_castSucc m d k' (by simp [k']; omega) i
    dsimp [bubbleLastAux]
    rw [ih]
    by_cases hik : i.val < k.val
    · have hk1 : i.castSucc ≠ k := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
      have hk2 : i.castSucc ≠ k' := fun h0 => by have := congrArg Fin.val h0; simp [k'] at this; omega
      have hs1 : k'.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by simp [k', Fin.lt_def]; omega)
      have hs2 : k.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)
      rw [hs1, hs2, swap_apply_of_ne_of_ne hk1 hk2]
    · by_cases hieq : i.val = k.val
      · have hs1 : k'.succAbove i = k := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [k', Fin.lt_def, hieq])]
          exact Fin.ext (by simp [hieq])
        have hs2 : k.succAbove i = k' := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hieq])]
          exact Fin.ext (by simp [k', hieq])
        rw [hs1, hs2, swap_apply_left]
      · have hgt : k.val < i.val := by omega
        have hs1 : k'.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [k', Fin.le_def]; omega)
        have hs2 : k.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
        have hne1 : i.succ ≠ k := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
        have hne2 : i.succ ≠ k' := fun h0 => by have := congrArg Fin.val h0; simp [k'] at this; omega
        rw [hs1, hs2, swap_apply_of_ne_of_ne hne1 hne2]

theorem bubbleLastAux_sign : ∀ (m d : ℕ) (k : Fin (m + 1)) (h : k.val + d = m),
    (Perm.sign (bubbleLastAux m d k h) : ℤ) = (-1 : ℤ) ^ d
  | m, 0, k, h => by simp [bubbleLastAux]
  | m, d + 1, k, h => by
    let k' : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    have hne : k ≠ k' := fun h0 => by have := congrArg Fin.val h0; simp [k'] at this
    have ih := bubbleLastAux_sign m d k' (by simp [k']; omega)
    dsimp [bubbleLastAux]
    rw [Perm.sign_mul, Perm.sign_swap hne, Units.val_mul, Units.val_neg,
      Units.val_one, ih, pow_succ']

def liftPermTwo {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 2)) :=
  τ.viaFintypeEmbedding (Fin.castAddEmb 2)

theorem liftPermTwo_castAdd {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    liftPermTwo τ (Fin.castAdd 2 i) = Fin.castAdd 2 (τ i) := by
  dsimp [liftPermTwo]
  exact Equiv.Perm.viaFintypeEmbedding_apply_image τ (Fin.castAddEmb 2) i

theorem liftPermTwo_natAdd {n : ℕ} (τ : Perm (Fin n)) (k : Fin 2) :
    liftPermTwo τ (Fin.natAdd n k) = Fin.natAdd n k := by
  dsimp [liftPermTwo]
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp at this
  omega

theorem liftPermTwo_sign {n : ℕ} (τ : Perm (Fin n)) :
    Perm.sign (liftPermTwo τ) = Perm.sign τ :=
  Equiv.Perm.viaFintypeEmbedding_sign τ (Fin.castAddEmb 2)

theorem omitTwoEmb_eq_succAbove {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (i : Fin n) :
    let a' : Fin (n + 1) := ⟨a.val, by omega⟩
    omitTwoEmb hab i = b.succAbove (a'.succAbove i) := by
  intro a'
  let f : Fin n → Fin (n + 2) := fun j => b.succAbove (a'.succAbove j)
  have hf_strict : StrictMono f := b.succAboveOrderEmb.strictMono.comp a'.succAboveOrderEmb.strictMono
  have hf_mem : ∀ j : Fin n, f j ∈ omitTwoSet a b := by
    intro j
    dsimp [omitTwoSet, f]
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, b.succAbove_ne (a'.succAbove j), Finset.mem_univ _⟩
    intro heq
    have ha_eq : b.succAbove a' = a := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (show a'.castSucc < b from Fin.lt_def.mpr hab)]
      exact Fin.ext rfl
    rw [← ha_eq] at heq
    exact a'.succAbove_ne j (b.succAboveOrderEmb.injective heq)
  have heq := Finset.orderEmbOfFin_unique (omitTwoSet_card hab) hf_mem hf_strict
  exact (congrFun heq i).symm

noncomputable def esym {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℤ) : R :=
  if 0 ≤ k ∧ k ≤ n then
    (-1 : R) ^ k.toNat * (∏ i : Fin n, (X - C (x i))).coeff (n - k.toNat)
  else 0

theorem prod_X_sub_coeff {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (r : ℕ) (hr : r ≤ n) :
    (∏ i : Fin n, (X - C (x i))).coeff r = (-1 : R) ^ (n - r) * esym x (n - r : ℤ) := by
  have h0 : (0 : ℤ) ≤ (n - r : ℤ) ∧ (n - r : ℤ) ≤ n := by omega
  have hto : ((n - r : ℤ)).toNat = n - r := by omega
  simp only [esym, if_pos h0, hto, Nat.sub_sub_self hr, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

theorem det_vandermonde_omit_two {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    {a b : Fin (n + 2)} (hab : a < b) :
    (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val).det =
      (Matrix.vandermonde x).det *
        (esym x (n - a.val : ℤ) * esym x (n + 1 - b.val : ℤ) -
         esym x (n + 1 - a.val : ℤ) * esym x (n - b.val : ℤ)) := by
  let U := (X : R[X])
  let y : Fin (n + 2) → R[X][X] := fun i =>
    if hi : i.val < n then C (C (x ⟨i.val, hi⟩))
    else if i.val = n then C U
    else X
  let a' : Fin (n + 1) := ⟨a.val, by omega⟩
  let σ₀ : Perm (Fin (n + 2)) :=
    bubbleLastAux (n + 1) (n + 1 - b.val) b (by omega) *
    (bubbleLastAux n (n - a.val) a' (by simp [a']; omega)).viaFintypeEmbedding Fin.castSuccEmb
  have hσ₀_sign : (Perm.sign σ₀ : ℤ) = (-1 : ℤ) ^ (2 * n + 1 - a.val - b.val) := by
    dsimp [σ₀]
    rw [Perm.sign_mul, Equiv.Perm.viaFintypeEmbedding_sign, Units.val_mul,
      bubbleLastAux_sign, bubbleLastAux_sign, ← pow_add]
    congr 1; omega
  have hσ₀_n1 : σ₀ (Fin.natAdd n 1) = b := by
    have hlast : (Fin.natAdd n 1 : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp)
    rw [hlast]
    dsimp [σ₀]
    have hfix : (bubbleLastAux n (n - a.val) a' (by simp [a']; omega)).viaFintypeEmbedding
        Fin.castSuccEmb (Fin.last (n + 1)) = Fin.last (n + 1) := by
      apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this; omega
    rw [hfix, bubbleLastAux_last]
  have hσ₀_n : σ₀ (Fin.natAdd n 0) = a := by
    have hn0 : (Fin.natAdd n 0 : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext (by simp)
    rw [hn0]
    dsimp [σ₀]
    have himg := Equiv.Perm.viaFintypeEmbedding_apply_image
      (bubbleLastAux n (n - a.val) a' (by simp [a']; omega)) Fin.castSuccEmb (Fin.last n)
    change bubbleLastAux (n + 1) (n + 1 - b.val) b _
      (((bubbleLastAux n (n - a.val) a' _).viaFintypeEmbedding Fin.castSuccEmb)
        (Fin.castSuccEmb (Fin.last n))) = a
    rw [himg, Fin.castSuccEmb_apply, bubbleLastAux_last, bubbleLastAux_castSucc,
      Fin.succAbove_of_castSucc_lt _ _ (show a'.castSucc < b from Fin.lt_def.mpr hab)]
    exact Fin.ext rfl
  have hσ₀_i : ∀ i : Fin n, σ₀ (Fin.castAdd 2 i) = omitTwoEmb hab i := by
    intro i
    have hi_eq : (Fin.castAdd 2 i : Fin (n + 2)) = (i.castSucc).castSucc := Fin.ext (by simp)
    rw [hi_eq]
    dsimp [σ₀]
    have himg := Equiv.Perm.viaFintypeEmbedding_apply_image
      (bubbleLastAux n (n - a.val) a' (by simp [a']; omega)) Fin.castSuccEmb i.castSucc
    change bubbleLastAux (n + 1) (n + 1 - b.val) b _
      (((bubbleLastAux n (n - a.val) a' _).viaFintypeEmbedding Fin.castSuccEmb)
        (Fin.castSuccEmb i.castSucc)) = omitTwoEmb hab i
    rw [himg, Fin.castSuccEmb_apply, bubbleLastAux_castSucc, bubbleLastAux_castSucc]
    exact (omitTwoEmb_eq_succAbove hab i).symm
  have hLHS : (((Matrix.vandermonde y).det.coeff b.val).coeff a.val) =
      (-1 : R) ^ (2 * n + 1 - a.val - b.val) *
        (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val).det := by
    rw [← det_transpose (Matrix.vandermonde y), det_apply']
    simp only [finsetSum_coeff, transpose_apply, vandermonde_apply]
    have hsplit : ∀ σ : Perm (Fin (n + 2)),
        (((Perm.sign σ : ℤ) : R[X][X]) * ∏ j : Fin (n + 2), y j ^ (σ j).val) =
        C (C (((Perm.sign σ : ℤ) : R) * ∏ i : Fin n, x i ^ (σ (Fin.castAdd 2 i)).val) *
            X ^ (σ (Fin.natAdd n 0)).val) * X ^ (σ (Fin.natAdd n 1)).val := by
      intro σ
      have hprod := Fin.prod_univ_add (fun j : Fin (n + 2) => y j ^ (σ j).val)
      rw [Fin.prod_univ_two] at hprod
      have hy_i : ∀ i : Fin n, y (Fin.castAdd 2 i) = C (C (x i)) := fun i => by
        dsimp [y]; rw [if_pos i.isLt]
      have hy_0 : y (Fin.natAdd n 0) = C U := by
        dsimp [y]; rw [dif_neg (by simp), if_pos (by simp)]
      have hy_1 : y (Fin.natAdd n 1) = X := by
        dsimp [y]; rw [dif_neg (by simp), if_neg (by simp)]
      have hU : U = X := rfl
      rw [hprod, Finset.prod_congr rfl fun i _ => by rw [hy_i i, ← C_pow, ← C_pow],
        ← map_prod C, ← map_prod C, hy_0, hy_1, hU, ← C_pow]
      have hsign : ((Perm.sign σ : ℤ) : R[X][X]) = C (C ((Perm.sign σ : ℤ) : R)) := by
        rw [← C_eq_intCast, ← C_eq_intCast]
      rw [hsign]
      simp only [← mul_assoc, ← C_mul]
    have hterm : ∀ σ : Perm (Fin (n + 2)),
        ((((Perm.sign σ : ℤ) : R[X][X]) * ∏ j : Fin (n + 2), y j ^ (σ j).val).coeff b.val).coeff
            a.val =
          if σ (Fin.natAdd n 1) = b ∧ σ (Fin.natAdd n 0) = a then
            ((Perm.sign σ : ℤ) : R) * ∏ i : Fin n, x i ^ (σ (Fin.castAdd 2 i)).val
          else 0 := by
      intro σ
      rw [hsplit σ, coeff_C_mul_X_pow]
      by_cases hb : σ (Fin.natAdd n 1) = b
      · have hbv : (σ (Fin.natAdd n 1)).val = b.val := congrArg Fin.val hb
        rw [if_pos hbv.symm, coeff_C_mul_X_pow]
        by_cases ha : σ (Fin.natAdd n 0) = a
        · have hav : (σ (Fin.natAdd n 0)).val = a.val := congrArg Fin.val ha
          rw [if_pos hav.symm, if_pos ⟨hb, ha⟩]
        · have hav : a.val ≠ (σ (Fin.natAdd n 0)).val := fun h => ha (Fin.ext h.symm)
          rw [if_neg hav, if_neg (by tauto)]
      · have hbv : b.val ≠ (σ (Fin.natAdd n 1)).val := fun h => hb (Fin.ext h.symm)
        rw [if_neg hbv, coeff_zero, if_neg (by tauto)]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    have hfilt : (∑ σ : Perm (Fin (n + 2)),
          if σ (Fin.natAdd n 1) = b ∧ σ (Fin.natAdd n 0) = a then
            ((Perm.sign σ : ℤ) : R) * ∏ i : Fin n, x i ^ (σ (Fin.castAdd 2 i)).val
          else 0) =
        ∑ τ : Perm (Fin n),
          ((Perm.sign (σ₀ * liftPermTwo τ) : ℤ) : R) *
            ∏ i : Fin n, x i ^ ((σ₀ * liftPermTwo τ) (Fin.castAdd 2 i)).val := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun τ _ => σ₀ * liftPermTwo τ) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro τ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Perm.mul_apply, liftPermTwo_natAdd, hσ₀_n1]
        · rw [Perm.mul_apply, liftPermTwo_natAdd, hσ₀_n]
      · intro τ₁ _ τ₂ _ h
        have h' : liftPermTwo τ₁ = liftPermTwo τ₂ := mul_left_cancel h
        ext i
        have := congrArg (fun p : Perm (Fin (n + 2)) => p (Fin.castAdd 2 i)) h'
        rw [liftPermTwo_castAdd, liftPermTwo_castAdd] at this
        exact congrArg Fin.val (Fin.castAdd_injective n 2 this)
      · intro σ hσ
        rw [Finset.mem_filter] at hσ
        rcases hσ.2 with ⟨hσb, hσa⟩
        let π := σ₀⁻¹ * σ
        have hπ_n1 : π (Fin.natAdd n 1) = Fin.natAdd n 1 := by
          dsimp [π]; rw [hσb, ← hσ₀_n1]; exact σ₀.symm_apply_apply _
        have hπ_n0 : π (Fin.natAdd n 0) = Fin.natAdd n 0 := by
          dsimp [π]; rw [hσa, ← hσ₀_n]; exact σ₀.symm_apply_apply _
        have hπ_lt : ∀ i : Fin n, (π (Fin.castAdd 2 i)).val < n := by
          intro i
          have h1 : π (Fin.castAdd 2 i) ≠ Fin.natAdd n 0 := fun h => by
            rw [← hπ_n0] at h
            have := congrArg Fin.val (π.injective h)
            simp at this; omega
          have h2 : π (Fin.castAdd 2 i) ≠ Fin.natAdd n 1 := fun h => by
            rw [← hπ_n1] at h
            have := congrArg Fin.val (π.injective h)
            simp at this; omega
          have hlt := (π (Fin.castAdd 2 i)).isLt
          have hne0 : (π (Fin.castAdd 2 i)).val ≠ n := fun h => h1 (Fin.ext (by simp [h]))
          have hne1 : (π (Fin.castAdd 2 i)).val ≠ n + 1 := fun h => h2 (Fin.ext (by simp [h]))
          omega
        let τ_fun : Fin n → Fin n := fun i => ⟨(π (Fin.castAdd 2 i)).val, hπ_lt i⟩
        have hτ_inj : Function.Injective τ_fun := fun i₁ i₂ h => by
          have hv : π (Fin.castAdd 2 i₁) = π (Fin.castAdd 2 i₂) :=
            Fin.ext (by simpa [τ_fun] using congrArg Fin.val h)
          exact Fin.castAdd_injective n 2 (π.injective hv)
        let τ : Perm (Fin n) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        have hπ_eq : liftPermTwo τ = π := by
          ext j
          refine Fin.addCases ?_ ?_ j
          · intro i
            rw [liftPermTwo_castAdd]
            rfl
          · intro k
            rw [liftPermTwo_natAdd]
            fin_cases k <;> simp [hπ_n0, hπ_n1]
        rw [hπ_eq]
        simp [π]
    rw [hfilt]
    have hdet_x : (∑ τ : Perm (Fin n),
          ((Perm.sign τ : ℤ) : R) * ∏ i : Fin n, x i ^ (omitTwoEmb hab (τ i)).val) =
        (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val).det := by
      rw [← det_transpose (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val), det_apply']
      simp
    rw [← hdet_x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Perm.sign_mul, liftPermTwo_sign, Units.val_mul, Int.cast_mul, hσ₀_sign]
    have hprod_x : (∏ i : Fin n, x i ^ ((σ₀ * liftPermTwo τ) (Fin.castAdd 2 i)).val) =
        ∏ i : Fin n, x i ^ (omitTwoEmb hab (τ i)).val := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Perm.mul_apply, liftPermTwo_castAdd, hσ₀_i]
    rw [hprod_x]
    push_cast
    ring
  have hRHS : (((Matrix.vandermonde y).det.coeff b.val).coeff a.val) =
      (-1 : R) ^ (2 * n + 1 - a.val - b.val) *
        ((Matrix.vandermonde x).det *
          (esym x (n - a.val : ℤ) * esym x (n + 1 - b.val : ℤ) -
           esym x (n + 1 - a.val : ℤ) * esym x (n - b.val : ℤ))) := by
    let P_x : R[X] := ∏ i : Fin n, (X - C (x i))
    have hvand : (Matrix.vandermonde y).det =
        C (C (Matrix.vandermonde x).det * P_x) * (X - C U) * P_x.map C := by
      rw [Matrix.det_vandermonde y, Matrix.det_vandermonde x]
      have hsplitProd : ∀ (f : Fin (n + 2) → Fin (n + 2) → R[X][X]),
          (∏ i : Fin (n + 2), ∏ j ∈ Finset.Ioi i, f i j) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (Fin.castAdd 2 i) (Fin.castAdd 2 j)) *
          (∏ i : Fin n, f (Fin.castAdd 2 i) (Fin.natAdd n 0)) *
          (f (Fin.natAdd n 0) (Fin.natAdd n 1)) *
          (∏ i : Fin n, f (Fin.castAdd 2 i) (Fin.natAdd n 1)) := by
        intro f
        rw [Fin.prod_univ_add, Fin.prod_univ_two]
        have hIoi_n0 : (∏ j ∈ Finset.Ioi (Fin.natAdd n (0 : Fin 2)),
              f (Fin.natAdd n (0 : Fin 2)) j) =
            f (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) := by
          have hset : Finset.Ioi (Fin.natAdd n (0 : Fin 2)) = {Fin.natAdd n (1 : Fin 2)} := by
            ext k
            have hk := k.isLt
            simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff,
              Fin.val_natAdd]
            omega
          rw [hset, Finset.prod_singleton]
        have hIoi_n1 : (∏ j ∈ Finset.Ioi (Fin.natAdd n (1 : Fin 2)),
              f (Fin.natAdd n (1 : Fin 2)) j) = 1 := by
          have hset : Finset.Ioi (Fin.natAdd n (1 : Fin 2)) = ∅ := by
            ext k
            have := k.isLt
            simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def,
              Fin.val_natAdd]
            omega
          rw [hset, Finset.prod_empty]
        have hIoi_cast : ∀ i : Fin n,
            (∏ j ∈ Finset.Ioi (Fin.castAdd 2 i), f (Fin.castAdd 2 i) j) =
            (∏ j ∈ Finset.Ioi i, f (Fin.castAdd 2 i) (Fin.castAdd 2 j)) *
            f (Fin.castAdd 2 i) (Fin.natAdd n 0) * f (Fin.castAdd 2 i) (Fin.natAdd n 1) := by
          intro i
          have hdisj : Disjoint
              ((Finset.Ioi i).image (Fin.castAdd 2))
              ({Fin.natAdd n 0, Fin.natAdd n 1} : Finset (Fin (n + 2))) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_insert,
              Finset.mem_singleton] at hk1 hk2
            rcases hk1 with ⟨j, _, rfl⟩
            rcases hk2 with h | h <;> { have := congrArg Fin.val h; simp at this; omega }
          have hset : Finset.Ioi (Fin.castAdd 2 i) =
              ((Finset.Ioi i).image (Fin.castAdd 2)) ∪ {Fin.natAdd n 0, Fin.natAdd n 1} := by
            ext k
            simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
              Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
            constructor
            · intro hk
              by_cases hkn : k.val < n
              · left; exact ⟨⟨k.val, hkn⟩, by simpa using hk, rfl⟩
              · right; have hlt := k.isLt; simp at hk ⊢; omega
            · rintro (⟨j, hj, h⟩ | h | h)
              · rw [← h]; simpa using hj
              · rw [h]; simp
              · rw [h]; simp
          rw [hset, Finset.prod_union hdisj,
            Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective n 2 h),
            Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this),
            mul_assoc]
        rw [hIoi_n0, hIoi_n1, mul_one]
        simp_rw [hIoi_cast, Finset.prod_mul_distrib]
        ring
      rw [hsplitProd (fun i j => y j - y i)]
      have hy_i : ∀ i : Fin n, y (Fin.castAdd 2 i) = C (C (x i)) := fun i => by
        dsimp [y]; rw [if_pos i.isLt]
      have hy_0 : y (Fin.natAdd n 0) = C U := by
        dsimp [y]; rw [dif_neg (by simp), if_pos (by simp)]
      have hy_1 : y (Fin.natAdd n 1) = X := by
        dsimp [y]; rw [dif_neg (by simp), if_neg (by simp)]
      have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y (Fin.castAdd 2 j) - y (Fin.castAdd 2 i))) =
          C (C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i))) := by
        simp_rw [hy_i, ← C_sub, ← map_prod C]
      have h2 : (∏ i : Fin n, (y (Fin.natAdd n 0) - y (Fin.castAdd 2 i))) = C P_x := by
        simp_rw [hy_0, hy_i, ← C_sub]
        rw [← map_prod C]
      have h3 : y (Fin.natAdd n 1) - y (Fin.natAdd n 0) = X - C U := by
        rw [hy_1, hy_0]
      have h4 : (∏ i : Fin n, (y (Fin.natAdd n 1) - y (Fin.castAdd 2 i))) = P_x.map C := by
        simp_rw [hy_1, hy_i]
        dsimp [P_x]
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      rw [h1, h2, h3, h4, ← C_mul]
    rw [hvand]
    have hcoeff_b : (C (C (Matrix.vandermonde x).det * P_x) * (X - C U) * P_x.map C).coeff b.val =
        (C (Matrix.vandermonde x).det * P_x) *
          (C (P_x.coeff (b.val - 1)) - U * C (P_x.coeff b.val)) := by
      have hb_pos : 0 < b.val := lt_of_le_of_lt (Nat.zero_le a.val) hab
      obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos.ne'
      rw [mul_assoc, coeff_C_mul, sub_mul, coeff_sub, hb', coeff_X_mul, coeff_C_mul,
        Polynomial.coeff_map]
      simp
    rw [hcoeff_b]
    have hU : U = X := rfl
    have hexpr : C (Matrix.vandermonde x).det * P_x *
          (C (P_x.coeff (b.val - 1)) - U * C (P_x.coeff b.val)) =
        C ((Matrix.vandermonde x).det * P_x.coeff (b.val - 1)) * P_x -
        C ((Matrix.vandermonde x).det * P_x.coeff b.val) * (P_x * X) := by
      rw [hU]; simp only [C_mul]; ring
    rw [hexpr, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases ha0 : a.val = 0
    · have hPX0 : (P_x * X).coeff a.val = 0 := by rw [ha0, coeff_mul_X_zero]
      rw [hPX0]
      have hb_pos : 1 ≤ b.val := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le a.val) hab)
      have hb_le : b.val - 1 ≤ n := by omega
      have hP_b1 : P_x.coeff (b.val - 1) = (-1 : R) ^ (n - (b.val - 1)) * esym x (n + 1 - b.val : ℤ) := by
        have h := prod_X_sub_coeff x (b.val - 1) hb_le
        dsimp [P_x]; rw [h]
        congr 2; omega
      have hP_a : P_x.coeff a.val = (-1 : R) ^ (n - a.val) * esym x (n - a.val : ℤ) := by
        have h := prod_X_sub_coeff x a.val (by omega)
        dsimp [P_x]; rw [h]
      have hes_a : esym x (n + 1 - a.val : ℤ) = 0 := by
        dsimp [esym]
        rw [if_neg (by omega)]
      rw [hP_b1, hP_a, hes_a]
      have hexp : n - (b.val - 1) + (n - a.val) = 2 * n + 1 - a.val - b.val := by omega
      simp only [sub_zero, mul_zero, zero_mul]
      calc (Matrix.vandermonde x).det *
            ((-1 : R) ^ (n - (b.val - 1)) * esym x (↑n + 1 - ↑↑b)) *
              ((-1 : R) ^ (n - ↑a) * esym x (↑n - ↑a))
          = (-1 : R) ^ (n - (b.val - 1) + (n - a.val)) *
              ((Matrix.vandermonde x).det * (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b))) := by
            rw [pow_add]; ring
        _ = (-1 : R) ^ (2 * n + 1 - a.val - b.val) *
              ((Matrix.vandermonde x).det * (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b))) := by
            rw [hexp]
    · have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
      obtain ⟨a0, ha0_eq⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      have ha0_sub : a0 = a.val - 1 := by omega
      rw [ha0_eq, coeff_mul_X, ← ha0_eq, ha0_sub]
      have hb_pos : 1 ≤ b.val := by omega
      have hP_b1 : P_x.coeff (b.val - 1) = (-1 : R) ^ (n - (b.val - 1)) * esym x (n + 1 - b.val : ℤ) := by
        have h := prod_X_sub_coeff x (b.val - 1) (by omega)
        dsimp [P_x]; rw [h]; congr 2; omega
      have hP_a : P_x.coeff a.val = (-1 : R) ^ (n - a.val) * esym x (n - a.val : ℤ) := by
        have h := prod_X_sub_coeff x a.val (by omega)
        dsimp [P_x]; rw [h]
      have hP_a1 : P_x.coeff (a.val - 1) = (-1 : R) ^ (n - (a.val - 1)) * esym x (n + 1 - a.val : ℤ) := by
        have h := prod_X_sub_coeff x (a.val - 1) (by omega)
        dsimp [P_x]; rw [h]; congr 2; omega
      by_cases hbn : b.val ≤ n
      · have hP_b : P_x.coeff b.val = (-1 : R) ^ (n - b.val) * esym x (n - b.val : ℤ) := by
          have h := prod_X_sub_coeff x b.val hbn
          dsimp [P_x]; rw [h]
        have hexp1 : n - (b.val - 1) + (n - a.val) = 2 * n + 1 - a.val - b.val := by omega
        have hexp2 : n - b.val + (n - (a.val - 1)) = 2 * n + 1 - a.val - b.val := by omega
        rw [hP_b1, hP_a, hP_b, hP_a1]
        calc (Matrix.vandermonde x).det *
              ((-1 : R) ^ (n - (b.val - 1)) * esym x (↑n + 1 - ↑↑b)) *
                  ((-1 : R) ^ (n - ↑a) * esym x (↑n - ↑a)) -
                (Matrix.vandermonde x).det *
                  ((-1 : R) ^ (n - ↑↑b) * esym x (↑n - ↑↑b)) *
                  ((-1 : R) ^ (n - (a.val - 1)) * esym x (↑n + 1 - ↑a))
            = (Matrix.vandermonde x).det *
                ((-1 : R) ^ (n - (b.val - 1) + (n - a.val)) *
                    (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b)) -
                  (-1 : R) ^ (n - b.val + (n - (a.val - 1))) *
                    (esym x (↑n + 1 - ↑a) * esym x (↑n - ↑↑b))) := by
              simp only [pow_add]; ring
          _ = (-1 : R) ^ (2 * n + 1 - a.val - b.val) *
                ((Matrix.vandermonde x).det *
                  (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b) -
                   esym x (↑n + 1 - ↑a) * esym x (↑n - ↑↑b))) := by
              rw [hexp1, hexp2]; ring
      · have hb_eq : b.val = n + 1 := by omega
        have hP_b_deg : P_x.natDegree ≤ n := by
          dsimp [P_x]
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (X - C (x i)).natDegree ≤ 1 :=
            fun i _ => Polynomial.natDegree_X_sub_C_le (x i)
          have h2 := Finset.sum_le_sum h1
          simpa using h2
        have hP_b : P_x.coeff b.val = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_b_deg (by omega))
        have hes_b : esym x (n - b.val : ℤ) = 0 := by
          dsimp [esym]; rw [if_neg (by omega)]
        rw [hP_b1, hP_a, hP_b, hes_b]
        have hexp1 : n - (b.val - 1) + (n - a.val) = 2 * n + 1 - a.val - b.val := by omega
        simp only [zero_mul, mul_zero, sub_zero]
        calc (Matrix.vandermonde x).det *
              ((-1 : R) ^ (n - (b.val - 1)) * esym x (↑n + 1 - ↑↑b)) *
                ((-1 : R) ^ (n - ↑a) * esym x (↑n - ↑a))
            = (-1 : R) ^ (n - (b.val - 1) + (n - a.val)) *
                ((Matrix.vandermonde x).det * (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b))) := by
              rw [pow_add]; ring
          _ = (-1 : R) ^ (2 * n + 1 - a.val - b.val) *
                ((Matrix.vandermonde x).det * (esym x (↑n - ↑a) * esym x (↑n + 1 - ↑↑b))) := by
              rw [hexp1]
  have hcomb := hLHS.symm.trans hRHS
  exact ((isUnit_neg_one.pow _ : IsUnit ((-1 : R) ^ (2 * n + 1 - a.val - b.val)))).mul_left_cancel hcomb

def twoSet {n : ℕ} (a b : Fin (n + 2)) : Finset (Fin (n + 2)) := {a, b}

theorem twoSet_card {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    (twoSet a b).card = 2 :=
  Finset.card_pair hab.ne

noncomputable def twoEmb {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    Fin 2 ↪o Fin (n + 2) :=
  (twoSet a b).orderEmbOfFin (twoSet_card hab)

theorem twoEmb_zero {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    twoEmb hab 0 = a := by
  let f : Fin 2 → Fin (n + 2) := fun i => if i = 0 then a else b
  have hf_mem : ∀ i : Fin 2, f i ∈ twoSet a b := fun i => by
    fin_cases i <;> simp [f, twoSet]
  have hf_strict : StrictMono f := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact hab
  have heq := Finset.orderEmbOfFin_unique (twoSet_card hab) hf_mem hf_strict
  exact (congrFun heq 0).symm

theorem twoEmb_one {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    twoEmb hab 1 = b := by
  let f : Fin 2 → Fin (n + 2) := fun i => if i = 0 then a else b
  have hf_mem : ∀ i : Fin 2, f i ∈ twoSet a b := fun i => by
    fin_cases i <;> simp [f, twoSet]
  have hf_strict : StrictMono f := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact hab
  have heq := Finset.orderEmbOfFin_unique (twoSet_card hab) hf_mem hf_strict
  exact (congrFun heq 1).symm

theorem omitTwoEmb_rev {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (j : Fin n) :
    n + 1 - (omitTwoEmb hab j).val = (omitTwoEmb (Fin.rev_lt_rev.mpr hab) (Fin.rev j)).val := by
  have hb'a' : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
  let f : Fin n → Fin (n + 2) := fun k => Fin.rev (omitTwoEmb hab (Fin.rev k))
  have hf_strict : StrictMono f := fun k₁ k₂ hk => by
    dsimp [f]
    exact Fin.rev_lt_rev.mpr ((omitTwoEmb hab).strictMono (Fin.rev_lt_rev.mpr hk))
  have hf_mem : ∀ k : Fin n, f k ∈ omitTwoSet (Fin.rev b) (Fin.rev a) := by
    intro k
    have hmem := Finset.orderEmbOfFin_mem (omitTwoSet a b) (omitTwoSet_card hab) (Fin.rev k)
    dsimp [omitTwoSet] at hmem ⊢
    rw [Finset.mem_erase, Finset.mem_erase] at hmem ⊢
    refine ⟨?_, ?_, Finset.mem_univ _⟩
    · intro h
      have h' : omitTwoEmb hab (Fin.rev k) = b := by
        simpa [f, Fin.rev_rev] using congrArg Fin.rev h
      exact hmem.2.1 h'
    · intro h
      have h' : omitTwoEmb hab (Fin.rev k) = a := by
        simpa [f, Fin.rev_rev] using congrArg Fin.rev h
      exact hmem.1 h'
  have heq := Finset.orderEmbOfFin_unique (omitTwoSet_card hb'a') hf_mem hf_strict
  have hrev := congrFun heq (Fin.rev j)
  dsimp [f] at hrev
  rw [Fin.rev_rev] at hrev
  have hval : (Fin.rev (omitTwoEmb hab j)).val = (omitTwoEmb hb'a' (Fin.rev j)).val :=
    congrArg Fin.val hrev
  rw [← hval, Fin.val_rev]
  omega

theorem det_comp_col_perm {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (σ : Perm (Fin n)) :
    (Matrix.of fun i j => M i (σ j)).det = (Perm.sign σ : R) * M.det := by
  rw [det_apply', det_apply', Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod : (∏ i : Fin n, M ((τ * σ) i) (σ i)) = ∏ j : Fin n, M (τ j) j := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [Perm.mul_apply]
  simp only [of_apply, Equiv.coe_mulRight, hprod, Perm.sign_mul, Units.val_mul, Int.cast_mul]
  ring

theorem zmod_choose_ne_zero (p : ℕ) [Fact p.Prime] {m k : ℕ} (hm : m < p) (hk : k ≤ m) :
    (Nat.choose m k : ZMod p) ≠ 0 := by
  intro h0
  have hfac := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : ((Nat.choose m k * k.factorial * (m - k).factorial : ℕ) : ZMod p) =
      (m.factorial : ZMod p) := congrArg Nat.cast hfac
  push_cast at hcast
  rw [h0, zero_mul, zero_mul] at hcast
  exact zmod_factorial_ne_zero p m hm hcast.symm

noncomputable def L_mat (p : ℕ) : Matrix (Fin 2) (Fin ((p - 1) / 2 + 2)) (ZMod p) :=
  let n := (p - 1) / 2
  let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
  Matrix.of fun row r =>
    if row = 0 then (Nat.choose (n + 1) r.val : ZMod p)⁻¹ * esym x (n - r.val : ℤ)
    else (Nat.choose (n + 1) r.val : ZMod p)⁻¹ * esym x (n + 1 - r.val : ℤ)

noncomputable def R_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 2)) (Fin 2) (ZMod p) :=
  let n := (p - 1) / 2
  let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
  Matrix.of fun r col =>
    if col = 0 then esym x (r.val : ℤ)
    else esym x (r.val - 1 : ℤ)

theorem twoSet_inj {n : ℕ} {a₁ b₁ a₂ b₂ : Fin (n + 2)}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (heq : twoSet a₁ b₁ = twoSet a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 : a₁ ∈ twoSet a₂ b₂ := by rw [← heq]; simp [twoSet]
  have hb1 : b₁ ∈ twoSet a₂ b₂ := by rw [← heq]; simp [twoSet]
  have ha2 : a₂ ∈ twoSet a₁ b₁ := by rw [heq]; simp [twoSet]
  have hb2 : b₂ ∈ twoSet a₁ b₁ := by rw [heq]; simp [twoSet]
  simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 ha2 hb2
  have hv1 : a₁.val < b₁.val := h1
  have hv2 : a₂.val < b₂.val := h2
  rcases ha1 with rfl | rfl
  · rcases hb1 with rfl | rfl
    · exact absurd rfl (ne_of_lt h1)
    · exact ⟨rfl, rfl⟩
  · rcases hb1 with rfl | rfl
    · exact absurd (lt_trans hv2 hv1) (lt_irrefl _)
    · exact absurd rfl (ne_of_lt h1)

theorem omitTwoSet_compl {n : ℕ} (a b : Fin (n + 2)) :
    (omitTwoSet a b)ᶜ = twoSet a b := by
  ext z
  simp [omitTwoSet, twoSet]

noncomputable def equivTwoPairs (n : ℕ) :
    {q : Fin (n + 2) × Fin (n + 2) // q.1 < q.2} ≃
      {S : Finset (Fin (n + 2)) // S.card = 2} :=
  Equiv.ofBijective
    (fun q => ⟨twoSet q.1.1 q.1.2, twoSet_card q.2⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩ h
        have heq := congrArg Subtype.val h
        rcases twoSet_inj h1 h2 heq with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨S, hS⟩
        let e := S.orderEmbOfFin hS
        have hab : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
        have hset : twoSet (e 0) (e 1) = S := by
          rw [← Finset.image_orderEmbOfFin_univ S hS]
          ext z
          simp only [twoSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨k, rfl⟩
            fin_cases k
            · left; rfl
            · right; rfl
        exact ⟨⟨(e 0, e 1), hab⟩, Subtype.ext hset⟩)

noncomputable def equivOmitTwoPairs (n : ℕ) :
    {q : Fin (n + 2) × Fin (n + 2) // q.1 < q.2} ≃
      {S : Finset (Fin (n + 2)) // S.card = n} :=
  Equiv.ofBijective
    (fun q => ⟨omitTwoSet q.1.1 q.1.2, omitTwoSet_card q.2⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩ h
        have heq := congrArg (fun s : {S : Finset (Fin (n + 2)) // S.card = n} => (s.1)ᶜ) h
        simp only [omitTwoSet_compl] at heq
        rcases twoSet_inj h1 h2 heq with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨S, hS⟩
        have hTc : Sᶜ.card = 2 := by
          rw [Finset.card_compl, Fintype.card_fin, hS]
          omega
        obtain ⟨q, hq⟩ := (equivTwoPairs n).bijective.2 ⟨Sᶜ, hTc⟩
        have hq' := congrArg (fun s : {T : Finset (Fin (n + 2)) // T.card = 2} => (s.1)ᶜ) hq
        have hset : omitTwoSet q.1.1 q.1.2 = S := by
          change (twoSet q.1.1 q.1.2)ᶜ = (Sᶜ)ᶜ at hq'
          rw [← omitTwoSet_compl, compl_compl, compl_compl] at hq'
          exact hq'
        exact ⟨q, Subtype.ext hset⟩)

theorem D_mod_p_eq_prod_det_LR (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1) :
    ∃ c : ZMod p, (OMA.S_mo_326890.D p 1 : ZMod p) = c * (L_mat p * R_mat p).det := by
  set n := (p - 1) / 2
  have hn_eq : 2 * n + 1 = p := by omega
  have hp_div : p / 2 = n := by omega
  have hn1_lt : n + 1 < p := by omega
  let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
  let U : Matrix (Fin n) (Fin (n + 2)) (ZMod p) :=
    Matrix.of fun i r => (Nat.choose (n + 1) r.val : ZMod p) * x i ^ r.val
  let V : Matrix (Fin (n + 2)) (Fin n) (ZMod p) :=
    Matrix.of fun r j => x j ^ (n + 1 - r.val)
  have hD_uv : (OMA.S_mo_326890.D p 1 : ZMod p) = (U * V).det := by
    rw [OMA.S_mo_326890.D]
    change (Int.castRingHom (ZMod p)) (Matrix.det _) = (U * V).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, Int.coe_castRingHom,
      Int.cast_mul, legendreSym.eq_pow, hp_div, U, V, mul_apply]
    push_cast
    have hadd : ((i : ZMod p) + 1 + 1 * ((j : ZMod p) + 1)) = x i + x j := by
      dsimp [x]; ring
    rw [hadd, ← pow_succ']
    have hbin : (x i + x j) ^ (n + 1) =
        ∑ r ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) r : ZMod p) * x i ^ r * x j ^ (n + 1 - r) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hbin, ← Fin.sum_univ_eq_sum_range]
  rw [hD_uv, det_mul_rect U V,
    ← Fintype.sum_equiv (equivOmitTwoPairs n)
      (fun q => (U.submatrix id (omitTwoEmb q.2)).det * (V.submatrix (omitTwoEmb q.2) id).det)
      _ (fun _ => rfl)]
  let revP : Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let Cprod : ZMod p := ∏ r : Fin (n + 2), (Nat.choose (n + 1) r.val : ZMod p)
  let c : ZMod p := Cprod * ((Perm.sign revP : ℤ) : ZMod p) * (Matrix.vandermonde x).det ^ 2
  refine ⟨c, ?_⟩
  rw [det_mul_rect (L_mat p) (R_mat p),
    ← Fintype.sum_equiv (equivTwoPairs n)
      (fun q => ((L_mat p).submatrix id (twoEmb q.2)).det *
        ((R_mat p).submatrix (twoEmb q.2) id).det)
      _ (fun _ => rfl),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases q with ⟨⟨a, b⟩, hab⟩
  dsimp only
  have hU_sub : (U.submatrix id (omitTwoEmb hab)).det =
      (∏ j : Fin n, (Nat.choose (n + 1) (omitTwoEmb hab j).val : ZMod p)) *
        (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val).det := by
    have hmat : U.submatrix id (omitTwoEmb hab) =
        (Matrix.of fun i j : Fin n => x i ^ (omitTwoEmb hab j).val) *
          Matrix.diagonal (fun j : Fin n => (Nat.choose (n + 1) (omitTwoEmb hab j).val : ZMod p)) := by
      ext i j
      simp [U, submatrix_apply, Matrix.mul_diagonal, mul_comm]
    rw [hmat, det_mul, det_diagonal, mul_comm]
  have hC_split : (∏ j : Fin n, (Nat.choose (n + 1) (omitTwoEmb hab j).val : ZMod p)) =
      Cprod * ((Nat.choose (n + 1) a.val : ZMod p)⁻¹ * (Nat.choose (n + 1) b.val : ZMod p)⁻¹) := by
    let f : Fin (n + 2) → ZMod p := fun r => (Nat.choose (n + 1) r.val : ZMod p)
    have huniv : twoSet a b ∪ omitTwoSet a b = Finset.univ := by
      ext z; simp [twoSet, omitTwoSet]; tauto
    have hdisj : Disjoint (twoSet a b) (omitTwoSet a b) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at hz1
      simp only [omitTwoSet, Finset.mem_erase, Finset.mem_univ, and_true] at hz2
      rcases hz1 with rfl | rfl
      · exact hz2.1 rfl
      · exact hz2.2 rfl
    have hC_eq : Cprod = f a * f b * ∏ j : Fin n, f (omitTwoEmb hab j) := by
      dsimp [Cprod]
      rw [← huniv, Finset.prod_union hdisj, twoSet, Finset.prod_pair hab.ne]
      congr 1
      rw [← Finset.image_orderEmbOfFin_univ (omitTwoSet a b) (omitTwoSet_card hab)]
      exact Finset.prod_image fun i _ j _ h => (omitTwoEmb hab).injective h
    have hfa : f a ≠ 0 := zmod_choose_ne_zero p hn1_lt (by omega)
    have hfb : f b ≠ 0 := zmod_choose_ne_zero p hn1_lt (by omega)
    rw [hC_eq]
    change ∏ j : Fin n, f (omitTwoEmb hab j) =
      f a * f b * (∏ j : Fin n, f (omitTwoEmb hab j)) * ((f a)⁻¹ * (f b)⁻¹)
    calc ∏ j : Fin n, f (omitTwoEmb hab j)
        = (f a * (f a)⁻¹) * (f b * (f b)⁻¹) * ∏ j : Fin n, f (omitTwoEmb hab j) := by
          rw [mul_inv_cancel₀ hfa, mul_inv_cancel₀ hfb, one_mul, one_mul]
      _ = f a * f b * (∏ j : Fin n, f (omitTwoEmb hab j)) * ((f a)⁻¹ * (f b)⁻¹) := by
          ring
  have hV_sub : (V.submatrix (omitTwoEmb hab) id).det =
      ((Perm.sign revP : ℤ) : ZMod p) *
        (Matrix.of fun i k : Fin n => x i ^ (omitTwoEmb (Fin.rev_lt_rev.mpr hab) k).val).det := by
    rw [← det_transpose (V.submatrix (omitTwoEmb hab) id)]
    have hmat : (V.submatrix (omitTwoEmb hab) id).transpose =
        Matrix.of fun i j : Fin n =>
          (Matrix.of fun r k : Fin n => x r ^ (omitTwoEmb (Fin.rev_lt_rev.mpr hab) k).val) i
            (revP j) := by
      ext i j
      simp only [transpose_apply, submatrix_apply, id_eq, of_apply, V]
      change x i ^ (n + 1 - (omitTwoEmb hab j).val) =
        x i ^ (omitTwoEmb (Fin.rev_lt_rev.mpr hab) (Fin.rev j)).val
      rw [omitTwoEmb_rev hab j]
    rw [hmat, det_comp_col_perm]
  have hL_det : ((L_mat p).submatrix id (twoEmb hab)).det =
      (Nat.choose (n + 1) a.val : ZMod p)⁻¹ * (Nat.choose (n + 1) b.val : ZMod p)⁻¹ *
        (esym x (n - a.val : ℤ) * esym x (n + 1 - b.val : ℤ) -
         esym x (n + 1 - a.val : ℤ) * esym x (n - b.val : ℤ)) := by
    rw [det_fin_two]
    dsimp only [submatrix_apply, id_eq, L_mat, of_apply]
    rw [twoEmb_zero, twoEmb_one]
    simp only [ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    change ((Nat.choose (n + 1) a.val : ZMod p)⁻¹ * esym x (n - a.val : ℤ)) *
        ((Nat.choose (n + 1) b.val : ZMod p)⁻¹ * esym x (n + 1 - b.val : ℤ)) -
      ((Nat.choose (n + 1) b.val : ZMod p)⁻¹ * esym x (n - b.val : ℤ)) *
        ((Nat.choose (n + 1) a.val : ZMod p)⁻¹ * esym x (n + 1 - a.val : ℤ)) = _
    ring
  have hR_det : ((R_mat p).submatrix (twoEmb hab) id).det =
      esym x (a.val : ℤ) * esym x (b.val - 1 : ℤ) -
      esym x (a.val - 1 : ℤ) * esym x (b.val : ℤ) := by
    rw [det_fin_two]
    dsimp only [submatrix_apply, id_eq, R_mat, of_apply]
    rw [twoEmb_zero, twoEmb_one]
    simp only [ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hV_vand := det_vandermonde_omit_two x (Fin.rev_lt_rev.mpr hab)
  have hrev_a : (Fin.rev a).val = n + 1 - a.val := by rw [Fin.val_rev]; omega
  have hrev_b : (Fin.rev b).val = n + 1 - b.val := by rw [Fin.val_rev]; omega
  have hV_simp :
      esym x (n - (Fin.rev b).val : ℤ) * esym x (n + 1 - (Fin.rev a).val : ℤ) -
      esym x (n + 1 - (Fin.rev b).val : ℤ) * esym x (n - (Fin.rev a).val : ℤ) =
      esym x (a.val : ℤ) * esym x (b.val - 1 : ℤ) -
      esym x (a.val - 1 : ℤ) * esym x (b.val : ℤ) := by
    rw [hrev_a, hrev_b]
    have ha_le : a.val ≤ n + 1 := by omega
    have hb_le : b.val ≤ n + 1 := by omega
    have e1 : (n : ℤ) - ((n + 1 - b.val : ℕ) : ℤ) = (b.val : ℤ) - 1 := by omega
    have e2 : (n : ℤ) + 1 - ((n + 1 - a.val : ℕ) : ℤ) = (a.val : ℤ) := by omega
    have e3 : (n : ℤ) + 1 - ((n + 1 - b.val : ℕ) : ℤ) = (b.val : ℤ) := by omega
    have e4 : (n : ℤ) - ((n + 1 - a.val : ℕ) : ℤ) = (a.val : ℤ) - 1 := by omega
    rw [e1, e2, e3, e4]
    ring
  rw [hU_sub, hC_split, det_vandermonde_omit_two x hab, hV_sub, hV_vand, hV_simp,
    hL_det, hR_det]
  dsimp [c]
  ring

/-! ## Step 4B: `evalDeriv` polynomial induction, Frobenius, and `D p 1 ≡ 0 (mod p)` -/

noncomputable def evalDeriv {R : Type*} [CommRing R] (P f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k) * (Polynomial.derivative^[k] f)

theorem evalDeriv_eq_sum_range {R : Type*} [CommRing R] (P f : R[X]) {N : ℕ}
    (hN : P.natDegree < N) :
    evalDeriv P f = ∑ k ∈ Finset.range N, C (P.coeff k) * (Polynomial.derivative^[k] f) := by
  dsimp [evalDeriv]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  have hlt : P.natDegree < k := by rw [Finset.mem_range] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]

theorem evalDeriv_zero {R : Type*} [CommRing R] (f : R[X]) : evalDeriv 0 f = 0 := by
  simp [evalDeriv]

theorem evalDeriv_add {R : Type*} [CommRing R] (P Q f : R[X]) :
    evalDeriv (P + Q) f = evalDeriv P f + evalDeriv Q f := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hQ : Q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hPQ : (P + Q).natDegree < N := (Polynomial.natDegree_add_le P Q).trans_lt (by omega)
  rw [evalDeriv_eq_sum_range (P + Q) f hPQ, evalDeriv_eq_sum_range P f hP,
    evalDeriv_eq_sum_range Q f hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_add, map_add, add_mul]

theorem evalDeriv_C {R : Type*} [CommRing R] (c : R) (f : R[X]) :
    evalDeriv (C c) f = C c * f := by
  rw [evalDeriv_eq_sum_range (C c) f (by rw [natDegree_C]; exact zero_lt_one)]
  simp

theorem evalDeriv_C_mul {R : Type*} [CommRing R] (c : R) (P f : R[X]) :
    evalDeriv (C c * P) f = C c * evalDeriv P f := by
  have hdeg : (C c * P).natDegree < P.natDegree + 1 :=
    (natDegree_C_mul_le c P).trans_lt (Nat.lt_succ_self _)
  rw [evalDeriv_eq_sum_range (C c * P) f hdeg, evalDeriv_eq_sum_range P f (Nat.lt_succ_self _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

theorem evalDeriv_X_mul {R : Type*} [CommRing R] (P f : R[X]) :
    evalDeriv (X * P) f = evalDeriv P (derivative f) := by
  have hdeg : (X * P).natDegree < P.natDegree + 2 := by
    refine (natDegree_mul_le (p := X) (q := P)).trans_lt ?_
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  rw [evalDeriv_eq_sum_range (X * P) f hdeg, Finset.sum_range_succ',
    coeff_X_mul_zero, map_zero, zero_mul, add_zero]
  rw [evalDeriv_eq_sum_range P (derivative f) (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_X_mul, Function.iterate_succ_apply]

theorem evalDeriv_derivative_comm {R : Type*} [CommRing R] (Q f : R[X]) :
    derivative (evalDeriv Q f) = evalDeriv Q (derivative f) := by
  dsimp [evalDeriv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative,
    Function.iterate_succ_apply derivative]

theorem evalDeriv_mul {R : Type*} [CommRing R] (P Q f : R[X]) :
    evalDeriv (P * Q) f = evalDeriv P (evalDeriv Q f) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, evalDeriv_add, evalDeriv_add, h₁, h₂]
  | monomial m c =>
    have hm : monomial m c = C c * X ^ m := by rw [C_mul_X_pow_eq_monomial]
    rw [hm, mul_assoc, evalDeriv_C_mul, evalDeriv_C_mul]
    congr 1
    clear hm
    induction m generalizing f with
    | zero => rw [pow_zero, one_mul, ← C_1, evalDeriv_C, C_1, one_mul]
    | succ m ih =>
      rw [pow_succ', mul_assoc, evalDeriv_X_mul, evalDeriv_X_mul, ih, evalDeriv_derivative_comm]

theorem evalDeriv_congr_mod {R : Type*} [CommRing R] {P Q f : R[X]}
    (h : ∀ k ≤ f.natDegree, P.coeff k = Q.coeff k) :
    evalDeriv P f = evalDeriv Q f := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hQ : Q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  rw [evalDeriv_eq_sum_range P f hP, evalDeriv_eq_sum_range Q f hQ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ f.natDegree
  · rw [h k hk]
  · rw [Polynomial.iterate_derivative_eq_zero (by omega), mul_zero, mul_zero]

theorem iterate_derivative_X_sub_C_mul {R : Type*} [CommRing R] (c : R) (f : R[X]) :
    ∀ k : ℕ, (derivative^[k + 1] ((X - C c) * f)) =
      (X - C c) * (derivative^[k + 1] f) + C ((k + 1 : ℕ) : R) * (derivative^[k] f)
  | 0 => by
    change derivative ((X - C c) * f) = (X - C c) * derivative f + C ((1 : ℕ) : R) * f
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, Nat.cast_one, C_1]
    ring
  | k + 1 => by
    have ih := iterate_derivative_X_sub_C_mul c f k
    rw [Function.iterate_succ_apply' derivative (k + 1), ih, derivative_add, derivative_mul,
      derivative_sub, derivative_X, derivative_C, derivative_C_mul]
    simp only [← Function.iterate_succ_apply' derivative, Nat.cast_succ, C_add, C_1]
    ring

theorem evalDeriv_X_sub_C_mul {R : Type*} [CommRing R] (P : R[X]) (c : R) (f : R[X]) :
    evalDeriv P ((X - C c) * f) = (X - C c) * evalDeriv P f + evalDeriv (derivative P) f := by
  have hN1 : P.natDegree < P.natDegree + 2 := by omega
  have hN2 : (derivative P).natDegree < P.natDegree + 1 :=
    (natDegree_derivative_le P).trans_lt (by omega)
  rw [evalDeriv_eq_sum_range P ((X - C c) * f) hN1, Finset.sum_range_succ']
  simp_rw [iterate_derivative_X_sub_C_mul, mul_add]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ x ∈ Finset.range (P.natDegree + 1),
        C (P.coeff (x + 1)) * ((X - C c) * derivative^[x + 1] f)) +
      C (P.coeff 0) * ((X - C c) * f) = (X - C c) * evalDeriv P f := by
    conv_rhs => rw [evalDeriv_eq_sum_range P f hN1, Finset.mul_sum, Finset.sum_range_succ']
    have hz : derivative^[0] f = f := rfl
    rw [hz]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · ring
  have h2 : (∑ x ∈ Finset.range (P.natDegree + 1),
        C (P.coeff (x + 1)) * (C ((x + 1 : ℕ) : R) * derivative^[x] f)) =
      evalDeriv (derivative P) f := by
    rw [evalDeriv_eq_sum_range (derivative P) f hN2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivative, map_mul, map_natCast, Nat.cast_add, Nat.cast_one, C_add, C_1,
      C_eq_natCast]
    ring
  have hzero : derivative^[0] ((X - C c) * f) = (X - C c) * f := rfl
  rw [hzero]
  linear_combination h1 + h2

theorem iterate_derivative_X_pow_le {R : Type*} [CommRing R] :
    ∀ k m : ℕ, k ≤ m → (derivative^[k] (X ^ m : R[X])) =
      C ((m.descFactorial k : ℕ) : R) * X ^ (m - k)
  | 0, m, _ => by simp
  | k + 1, m, hk => by
    have ih := @iterate_derivative_X_pow_le R _ k m (by omega)
    have hsub : m - k = m - (k + 1) + 1 := by omega
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, hsub, derivative_X_pow,
      Nat.descFactorial_succ, Nat.add_sub_cancel, ← hsub]
    simp only [Nat.cast_mul, map_mul, map_natCast]
    ring

theorem iterate_derivative_X_pow_lt {R : Type*} [CommRing R] {k m : ℕ} (hmk : m < k) :
    (derivative^[k] (X ^ m : R[X])) = 0 :=
  Polynomial.iterate_derivative_eq_zero ((natDegree_X_pow_le m (R := R)).trans_lt hmk)

theorem evalDeriv_X_pow_coeff {R : Type*} [CommRing R] (P : R[X]) (m r : ℕ) :
    (evalDeriv P (X ^ m)).coeff r =
      if r ≤ m then P.coeff (m - r) * ((m.descFactorial (m - r) : ℕ) : R) else 0 := by
  rw [evalDeriv_eq_sum_range P (X ^ m) (Nat.lt_succ_of_le (le_max_left P.natDegree m)),
    finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (max P.natDegree m + 1),
      (C (P.coeff k) * derivative^[k] (X ^ m : R[X])).coeff r =
      if k ≤ m ∧ r = m - k then P.coeff k * ((m.descFactorial k : ℕ) : R) else 0 := by
    intro k _
    by_cases hkm : k ≤ m
    · rw [iterate_derivative_X_pow_le k m hkm, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      by_cases hr : r = m - k <;> simp [hkm, hr]
    · have hmk : m < k := Nat.lt_of_not_le hkm
      rw [iterate_derivative_X_pow_lt hmk, mul_zero, coeff_zero]
      simp [hkm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hrm : r ≤ m
  · rw [if_pos hrm]
    refine (Finset.sum_eq_single (m - r) ?_ ?_).trans ?_
    · intro k _ hkne
      rw [if_neg]
      rintro ⟨hkm, rfl⟩
      exact hkne (by omega)
    · intro hm_not
      rw [Finset.mem_range] at hm_not
      omega
    · rw [if_pos ⟨Nat.sub_le m r, by omega⟩]
  · rw [if_neg hrm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hrm (Nat.sub_le m k)

noncomputable def g_poly (p m : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ Finset.range m, (X - C ((j + 1 : ℕ) : ZMod p))

theorem g_poly_natDegree (p m : ℕ) : (g_poly p m).natDegree ≤ m := by
  dsimp [g_poly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range m, (X - C ((j + 1 : ℕ) : ZMod p)).natDegree ≤ 1 :=
    fun j _ => Polynomial.natDegree_X_sub_C_le _
  simpa using Finset.sum_le_sum h1

theorem evalDeriv_E_pow_g (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) :
    ∀ m : ℕ, m ≤ (p - 1) / 2 → evalDeriv ((E_poly p) ^ (m + 1)) (g_poly p m) = X ^ m
  | 0, _ => by
    dsimp [g_poly]
    rw [pow_one, pow_zero]
    rw [evalDeriv_eq_sum_range (E_poly p) 1 (Nat.lt_succ_self _)]
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro k _ hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp [Function.iterate_succ_apply]
    · simp
    · simp [E_poly_coeff_zero]
  | m + 1, hm => by
    have ih := evalDeriv_E_pow_g p hp5 m (Nat.le_of_succ_le hm)
    have hg : g_poly p (m + 1) = (X - C ((m + 1 : ℕ) : ZMod p)) * g_poly p m := by
      dsimp [g_poly]
      rw [Finset.prod_range_succ, mul_comm]
    rw [hg, evalDeriv_X_sub_C_mul]
    have hpow : (E_poly p) ^ (m + 2) = E_poly p * (E_poly p) ^ (m + 1) := by ring
    have hderiv : derivative ((E_poly p) ^ (m + 2)) =
        C ((m + 2 : ℕ) : ZMod p) * derivative (E_poly p) * (E_poly p) ^ (m + 1) := by
      have hsub2 : m + 2 - 1 = m + 1 := rfl
      rw [derivative_pow, hsub2]
      ring
    rw [hpow, evalDeriv_mul, ih, ← hpow, hderiv, mul_assoc, evalDeriv_C_mul, evalDeriv_mul, ih]
    ext r
    rw [coeff_add, coeff_X_pow]
    set A := evalDeriv (E_poly p) (X ^ m)
    set B := evalDeriv (derivative (E_poly p)) (X ^ m)
    rw [sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hrgt : m + 1 < r
    · have hr0 : r ≠ 0 := by omega
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [hr', coeff_X_mul, ← hr']
      have hA1 : A.coeff (r - 1) = 0 := by
        dsimp [A]; rw [evalDeriv_X_pow_coeff, if_neg (by omega)]
      have hA0 : A.coeff r = 0 := by
        dsimp [A]; rw [evalDeriv_X_pow_coeff, if_neg (by omega)]
      have hB0 : B.coeff r = 0 := by
        dsimp [B]; rw [evalDeriv_X_pow_coeff, if_neg (by omega)]
      have hr'_sub : r' = r - 1 := by omega
      rw [hr'_sub, hA1, hA0, hB0, if_neg hrgt.ne']
      ring
    · by_cases hreq : r = m + 1
      · subst hreq
        have hA1 : A.coeff m = 1 := by
          dsimp [A]
          rw [evalDeriv_X_pow_coeff, if_pos le_rfl, Nat.sub_self, Nat.descFactorial_zero,
            E_poly_coeff_zero]
          simp
        have hA0 : A.coeff (m + 1) = 0 := by
          dsimp [A]; rw [evalDeriv_X_pow_coeff, if_neg (by omega)]
        have hB0 : B.coeff (m + 1) = 0 := by
          dsimp [B]; rw [evalDeriv_X_pow_coeff, if_neg (by omega)]
        simp [coeff_X_mul, hA1, hA0, hB0]
      · have hrm : r ≤ m := by omega
        rw [if_neg (by omega : r ≠ m + 1)]
        set k := m - r
        have hk_lt : k + 2 ≤ (p - 1) / 2 + 2 := by omega
        have hk2_lt_p : k + 2 < p := by omega
        have hk2_fac_ne : ((k + 2).factorial : ZMod p) ≠ 0 :=
          zmod_factorial_ne_zero p (k + 2) hk2_lt_p
        have hA0 : A.coeff r =
            ((k + 1).factorial : ZMod p)⁻¹ * ((m.descFactorial k : ℕ) : ZMod p) := by
          dsimp [A]
          rw [evalDeriv_X_pow_coeff, if_pos hrm, E_poly_coeff, if_pos (by omega)]
        have hB0 : B.coeff r =
            ((k + 1 : ℕ) : ZMod p) * ((k + 2).factorial : ZMod p)⁻¹ *
              ((m.descFactorial k : ℕ) : ZMod p) := by
          dsimp [B]
          rw [evalDeriv_X_pow_coeff, if_pos hrm, coeff_derivative, E_poly_coeff,
            if_pos (by omega)]
          push_cast; ring
        have hk1_fac_ne : ((k + 1).factorial : ZMod p) ≠ 0 :=
          zmod_factorial_ne_zero p (k + 1) (by omega)
        have hfac_k2 : ((k + 2).factorial : ZMod p) =
            ((k + 2 : ℕ) : ZMod p) * ((k + 1).factorial : ZMod p) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        apply mul_left_cancel₀ hk2_fac_ne
        rw [mul_zero]
        by_cases hr0 : r = 0
        · rw [hA0, hB0, hr0, coeff_X_mul_zero]
          have hrk : k = m := by omega
          rw [mul_add, mul_sub, mul_zero]
          have ht2 : ((k + 2).factorial : ZMod p) *
              (((m + 1 : ℕ) : ZMod p) * (((k + 1).factorial : ZMod p)⁻¹ *
                ((m.descFactorial k : ℕ) : ZMod p))) =
              ((m.descFactorial k : ℕ) : ZMod p) *
                (((m + 1 : ℕ) : ZMod p) * ((k + 2 : ℕ) : ZMod p)) := by
            rw [hfac_k2]; field_simp [hk1_fac_ne]
          have ht3 : ((k + 2).factorial : ZMod p) *
              (((m + 2 : ℕ) : ZMod p) * (((k + 1 : ℕ) : ZMod p) *
                ((k + 2).factorial : ZMod p)⁻¹ * ((m.descFactorial k : ℕ) : ZMod p))) =
              ((m.descFactorial k : ℕ) : ZMod p) *
                (((m + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) := by
            field_simp [hk2_fac_ne]
          rw [ht2, ht3, hrk]
          push_cast
          ring
        · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hr'_sub : r' = r - 1 := by omega
          rw [hr', coeff_X_mul, ← hr', hr'_sub, hA0, hB0]
          have hsub1 : m - (r - 1) = k + 1 := by omega
          have hk11 : k + 1 + 1 = k + 2 := rfl
          have hA1 : A.coeff (r - 1) =
              ((k + 2).factorial : ZMod p)⁻¹ *
                ((r : ZMod p) * ((m.descFactorial k : ℕ) : ZMod p)) := by
            dsimp [A]
            have hmr : m - k = r := by omega
            rw [evalDeriv_X_pow_coeff, if_pos (by omega), hsub1, Nat.descFactorial_succ, hmr,
              E_poly_coeff, if_pos (by omega), hk11]
            push_cast
            ring
          rw [hA1]
          have hrk_nat : r + k = m := by omega
          have hrk : (r : ZMod p) + (k : ZMod p) = (m : ZMod p) := by
            rw [← Nat.cast_add, hrk_nat]
          rw [mul_add, mul_sub]
          have ht1 : ((k + 2).factorial : ZMod p) *
              (((k + 2).factorial : ZMod p)⁻¹ *
                ((r : ZMod p) * ((m.descFactorial k : ℕ) : ZMod p))) =
              ((m.descFactorial k : ℕ) : ZMod p) * (r : ZMod p) := by
            field_simp [hk2_fac_ne]
          have ht2 : ((k + 2).factorial : ZMod p) *
              (((m + 1 : ℕ) : ZMod p) * (((k + 1).factorial : ZMod p)⁻¹ *
                ((m.descFactorial k : ℕ) : ZMod p))) =
              ((m.descFactorial k : ℕ) : ZMod p) *
                (((m + 1 : ℕ) : ZMod p) * ((k + 2 : ℕ) : ZMod p)) := by
            rw [hfac_k2]; field_simp [hk1_fac_ne]
          have ht3 : ((k + 2).factorial : ZMod p) *
              (((m + 2 : ℕ) : ZMod p) * (((k + 1 : ℕ) : ZMod p) *
                ((k + 2).factorial : ZMod p)⁻¹ * ((m.descFactorial k : ℕ) : ZMod p))) =
              ((m.descFactorial k : ℕ) : ZMod p) *
                (((m + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) := by
            field_simp [hk2_fac_ne]
          rw [ht1, ht2, ht3]
          have hlin : (r : ZMod p) - ((m + 1 : ℕ) : ZMod p) * ((k + 2 : ℕ) : ZMod p) +
              ((m + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) = 0 := by
            push_cast
            rw [← hrk]
            ring
          linear_combination ((m.descFactorial k : ℕ) : ZMod p) * hlin

theorem esym_eq_F_pow (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) :
    let n := (p - 1) / 2
    let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
    ∀ r : ℕ, r ≤ n →
      esym x (r : ℤ) = (-1 : ZMod p) ^ r * (n.factorial : ZMod p) *
        (((n - r).factorial : ZMod p)⁻¹) * ((F_poly p) ^ (n + 1)).coeff r := by
  intro n x r hr
  have hEFm : mkT p (n + 2) ((F_poly p) ^ (n + 1) * (E_poly p) ^ (n + 1)) = 1 := by
    have h1 : mkT p (n + 2) (F_poly p * E_poly p) = 1 := by
      rw [← map_one (mkT p (n + 2)), mkT_eq_iff]
      intro k hk
      rw [mul_comm, E_poly_mul_F_poly p k hk, coeff_one]
    rw [← mul_pow, map_pow, h1, one_pow]
  have hmod : ∀ k ≤ (g_poly p n).natDegree,
      ((F_poly p) ^ (n + 1) * (E_poly p) ^ (n + 1)).coeff k = (1 : (ZMod p)[X]).coeff k := by
    intro k hk
    have hk_lt : k < n + 2 := (hk.trans (g_poly_natDegree p n)).trans_lt (by omega)
    rw [← map_one (mkT p (n + 2)), mkT_eq_iff] at hEFm
    exact hEFm k hk_lt
  have hg_eval : g_poly p n = evalDeriv ((F_poly p) ^ (n + 1)) (X ^ n) := by
    calc g_poly p n = evalDeriv 1 (g_poly p n) := by rw [← C_1, evalDeriv_C, C_1, one_mul]
      _ = evalDeriv ((F_poly p) ^ (n + 1) * (E_poly p) ^ (n + 1)) (g_poly p n) :=
          (evalDeriv_congr_mod hmod).symm
      _ = evalDeriv ((F_poly p) ^ (n + 1)) (evalDeriv ((E_poly p) ^ (n + 1)) (g_poly p n)) :=
          evalDeriv_mul _ _ _
      _ = evalDeriv ((F_poly p) ^ (n + 1)) (X ^ n) := by
          rw [evalDeriv_E_pow_g p hp5 n le_rfl]
  have hg_prod : g_poly p n = ∏ i : Fin n, (X - C (x i)) := by
    dsimp [g_poly, x]
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => X - C ((j : ZMod p) + 1)) n]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Nat.cast_add]
  have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff (n - r)) hg_eval
  rw [hg_prod, prod_X_sub_coeff x (n - r) (by omega), evalDeriv_X_pow_coeff,
    if_pos (by omega)] at hcoeff
  have hsub1 : n - (n - r) = r := by omega
  have hsub2 : (n : ℤ) - ((n - r : ℕ) : ℤ) = (r : ℤ) := by omega
  rw [hsub1, hsub2] at hcoeff
  have hn_lt : n < p := by omega
  have hnr_fac_ne : ((n - r).factorial : ZMod p) ≠ 0 :=
    zmod_factorial_ne_zero p (n - r) (by omega)
  have hdesc_fac : ((n.descFactorial r : ℕ) : ZMod p) =
      (n.factorial : ZMod p) * (((n - r).factorial : ZMod p)⁻¹) := by
    have hnat : n.descFactorial r * (n - r).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial (n.choose r)]
      exact Nat.choose_mul_factorial_mul_factorial hr
    have hcast : ((n.descFactorial r : ℕ) : ZMod p) * ((n - r).factorial : ZMod p) =
        (n.factorial : ZMod p) := by
      rw [← Nat.cast_mul, hnat]
    rw [← hcast, mul_assoc, mul_inv_cancel₀ hnr_fac_ne, mul_one]
  rw [hdesc_fac] at hcoeff
  have hpow : (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc esym x (r : ℤ)
      = (-1 : ZMod p) ^ r * ((-1 : ZMod p) ^ r * esym x (r : ℤ)) := by
          rw [← mul_assoc, hpow, one_mul]
    _ = (-1 : ZMod p) ^ r *
          (((F_poly p) ^ (n + 1)).coeff r * ((n.factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹)) := by
          rw [hcoeff]
    _ = (-1 : ZMod p) ^ r * (n.factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹ *
          ((F_poly p) ^ (n + 1)).coeff r := by ring

theorem F_pow_2n2_coeff (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (k : ℕ) (hk : k < (p - 1) / 2 + 2) :
    ((F_poly p) ^ (2 * ((p - 1) / 2) + 2)).coeff k = (F_poly p).coeff k := by
  set n := (p - 1) / 2
  have hp_eq : 2 * n + 2 = p + 1 := by omega
  let G : (ZMod p)[X] :=
    ∑ i ∈ Finset.range (F_poly p).natDegree, C ((F_poly p).coeff (i + 1)) * X ^ i
  have hFG : F_poly p = 1 + X * G := by
    ext m
    rw [coeff_add, coeff_one]
    cases m with
    | zero => simp [F_poly_coeff_zero]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), zero_add, coeff_X_mul]
      dsimp [G]
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow, eq_comm (a := m)]
      rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [Finset.mem_range, not_lt] at hm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hm)
  have hchar : (1 + X * G) ^ p = 1 + X ^ p * G ^ p := by
    rw [add_pow_char, one_pow, mul_pow]
  rw [hp_eq, pow_succ', hFG, hchar, ← hFG, mul_add, mul_one, ← mul_assoc,
    mul_comm (F_poly p) (X ^ p), mul_assoc, coeff_add, coeff_X_pow_mul']
  rw [if_neg (by omega), add_zero]

theorem LR_01_eq_zero (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1) :
    (L_mat p * R_mat p) 0 1 = 0 := by
  set n := (p - 1) / 2
  have hp_ne9 : p ≠ 9 := fun h => by subst h; exact absurd hp.out (by decide)
  have hp13 : 13 ≤ p := by omega
  have hn6 : 6 ≤ n := by omega
  have hn_even : n % 2 = 0 := by omega
  have hn1_lt : n + 1 < p := by omega
  let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
  have hsum_eq : (L_mat p * R_mat p) 0 1 =
      ∑ r ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) r : ZMod p)⁻¹ * esym x (n - r : ℤ)) * esym x (r - 1 : ℤ) := by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
      (fun r => ((Nat.choose (n + 1) r : ZMod p)⁻¹ * esym x (n - r : ℤ)) * esym x (r - 1 : ℤ))
      (n + 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [L_mat, R_mat, of_apply]
    rfl
  rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ']
  have hr0 : ((Nat.choose (n + 1) 0 : ZMod p)⁻¹ * esym x (n - (0 : ℕ) : ℤ)) *
      esym x ((0 : ℕ) - 1 : ℤ) = 0 := by
    have hes : esym x ((0 : ℕ) - 1 : ℤ) = 0 := if_neg (by omega)
    rw [hes, mul_zero]
  have hr_last : ((Nat.choose (n + 1) (n + 1) : ZMod p)⁻¹ * esym x (n - ((n + 1 : ℕ) : ℤ))) *
      esym x (((n + 1 : ℕ) : ℤ) - 1) = 0 := by
    have hes : esym x (n - ((n + 1 : ℕ) : ℤ)) = 0 := if_neg (by omega)
    rw [hes, mul_zero, zero_mul]
  have hmid : ∀ r ∈ Finset.range n,
      ((Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹ * esym x (n - ((r + 1 : ℕ) : ℤ))) *
        esym x (((r + 1 : ℕ) : ℤ) - 1) =
      (-1 : ZMod p) ^ (n - 1) * (n.factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ *
        (((F_poly p) ^ (n + 1)).coeff (n - (r + 1)) * ((F_poly p) ^ (n + 1)).coeff r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have e1 : (n : ℤ) - ((r + 1 : ℕ) : ℤ) = ((n - (r + 1) : ℕ) : ℤ) := by omega
    have e2 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [e1, e2, esym_eq_F_pow p hp5 (n - (r + 1)) (by omega), esym_eq_F_pow p hp5 r (by omega)]
    have hsub : n - (n - (r + 1)) = r + 1 := by omega
    have hsub2 : n - r = n + 1 - (r + 1) := by omega
    rw [hsub, hsub2]
    have hch_ne : (Nat.choose (n + 1) (r + 1) : ZMod p) ≠ 0 :=
      zmod_choose_ne_zero p hn1_lt (by omega)
    have hr1_ne : ((r + 1).factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p (r + 1) (by omega)
    have hnr_ne : ((n + 1 - (r + 1)).factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p (n + 1 - (r + 1)) (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hn1_lt
    have hch_eq : (Nat.choose (n + 1) (r + 1) : ZMod p) *
        ((r + 1).factorial : ZMod p) * ((n + 1 - (r + 1)).factorial : ZMod p) =
        ((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ n + 1 by omega)
      rw [Nat.factorial_succ n] at h1
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, h1]
    have hcoeff_fac : (Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹ *
        ((n.factorial : ZMod p) * ((r + 1).factorial : ZMod p)⁻¹) *
        ((n.factorial : ZMod p) * ((n + 1 - (r + 1)).factorial : ZMod p)⁻¹) =
        (n.factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ := by
      have hprod_ne : (Nat.choose (n + 1) (r + 1) : ZMod p) * ((r + 1).factorial : ZMod p) *
          ((n + 1 - (r + 1)).factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hch_ne hr1_ne) hnr_ne) hn1_ne
      apply mul_left_cancel₀ hprod_ne
      calc _ = (n.factorial : ZMod p) ^ 2 * ((n + 1 : ℕ) : ZMod p) *
              ((Nat.choose (n + 1) (r + 1) : ZMod p) * (Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹) *
              (((r + 1).factorial : ZMod p) * ((r + 1).factorial : ZMod p)⁻¹) *
              (((n + 1 - (r + 1)).factorial : ZMod p) *
                ((n + 1 - (r + 1)).factorial : ZMod p)⁻¹) := by ring
        _ = (n.factorial : ZMod p) ^ 2 * ((n + 1 : ℕ) : ZMod p) := by
              rw [mul_inv_cancel₀ hch_ne, mul_inv_cancel₀ hr1_ne, mul_inv_cancel₀ hnr_ne]; ring
        _ = (n.factorial : ZMod p) *
              ((Nat.choose (n + 1) (r + 1) : ZMod p) * ((r + 1).factorial : ZMod p) *
                ((n + 1 - (r + 1)).factorial : ZMod p)) := by
              rw [hch_eq]; ring
        _ = _ := by
              calc _ = (Nat.choose (n + 1) (r + 1) : ZMod p) * ((r + 1).factorial : ZMod p) *
                      ((n + 1 - (r + 1)).factorial : ZMod p) * (n.factorial : ZMod p) *
                      (((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹) := by
                    rw [mul_inv_cancel₀ hn1_ne]; ring
                _ = _ := by ring
    have hsign : (-1 : ZMod p) ^ (n - (r + 1)) * (-1 : ZMod p) ^ r = (-1 : ZMod p) ^ (n - 1) := by
      rw [← pow_add]
      congr 1; omega
    calc ((Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹ *
          ((-1 : ZMod p) ^ (n - (r + 1)) * (n.factorial : ZMod p) *
            ((r + 1).factorial : ZMod p)⁻¹ * ((F_poly p) ^ (n + 1)).coeff (n - (r + 1)))) *
          ((-1 : ZMod p) ^ r * (n.factorial : ZMod p) * ((n + 1 - (r + 1)).factorial : ZMod p)⁻¹ *
            ((F_poly p) ^ (n + 1)).coeff r)
        = ((-1 : ZMod p) ^ (n - (r + 1)) * (-1 : ZMod p) ^ r) *
            ((Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹ *
              ((n.factorial : ZMod p) * ((r + 1).factorial : ZMod p)⁻¹) *
              ((n.factorial : ZMod p) * ((n + 1 - (r + 1)).factorial : ZMod p)⁻¹)) *
            (((F_poly p) ^ (n + 1)).coeff (n - (r + 1)) * ((F_poly p) ^ (n + 1)).coeff r) := by
            ring
      _ = _ := by rw [hsign, hcoeff_fac]; ring
  have hsum_mid : (∑ r ∈ Finset.range n,
        ((Nat.choose (n + 1) (r + 1) : ZMod p)⁻¹ * esym x (n - ((r + 1 : ℕ) : ℤ))) *
          esym x (((r + 1 : ℕ) : ℤ) - 1)) =
      (-1 : ZMod p) ^ (n - 1) * (n.factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ *
        ((F_poly p) ^ (2 * n + 2)).coeff (n - 1) := by
    rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum]
    congr 1
    have hmul : ((F_poly p) ^ (2 * n + 2)).coeff (n - 1) =
        ((F_poly p) ^ (n + 1) * (F_poly p) ^ (n + 1)).coeff (n - 1) := by
      rw [← pow_add, show n + 1 + (n + 1) = 2 * n + 2 by omega]
    rw [hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hnr : (n - 1).succ = n := by omega
    rw [hnr]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hsub : n - 1 - r = n - (r + 1) := by omega
    rw [hsub, mul_comm]
  have hF_odd : ((F_poly p) ^ (2 * n + 2)).coeff (n - 1) = 0 := by
    rw [F_pow_2n2_coeff p hp5 hp4 (n - 1) (by omega)]
    exact F_coeff_odd_eq_zero p hp5 (n - 1) (by omega) (by omega) (by omega)
  rw [hr0, hr_last, add_zero, add_zero, hsum_mid, hF_odd, mul_zero]

theorem LR_00_eq_zero (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (hFn : (F_poly p).coeff ((p - 1) / 2) = 0) :
    (L_mat p * R_mat p) 0 0 = 0 := by
  set n := (p - 1) / 2
  have hn1_lt : n + 1 < p := by omega
  let x : Fin n → ZMod p := fun i => (i : ZMod p) + 1
  have hsum_eq : (L_mat p * R_mat p) 0 0 =
      ∑ r ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) r : ZMod p)⁻¹ * esym x (n - r : ℤ)) * esym x (r : ℤ) := by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
      (fun r => ((Nat.choose (n + 1) r : ZMod p)⁻¹ * esym x (n - r : ℤ)) * esym x (r : ℤ))
      (n + 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [L_mat, R_mat, of_apply]
    rfl
  rw [hsum_eq, Finset.sum_range_succ]
  have hr_last : ((Nat.choose (n + 1) (n + 1) : ZMod p)⁻¹ * esym x (n - ((n + 1 : ℕ) : ℤ))) *
      esym x (n + 1 : ℤ) = 0 := by
    have hes : esym x (n - ((n + 1 : ℕ) : ℤ)) = 0 := by dsimp [esym]; rw [if_neg (by omega)]
    rw [hes, mul_zero, zero_mul]
  have hr_last' : ((Nat.choose (n + 1) (n + 1) : ZMod p)⁻¹ * esym x (↑n - ↑(n + 1))) *
      esym x ↑(n + 1) = 0 := hr_last
  rw [hr_last', add_zero]
  let a : ℕ → ZMod p := fun k => ((F_poly p) ^ (n + 1)).coeff k
  have hmid : ∀ r ∈ Finset.range (n + 1),
      ((Nat.choose (n + 1) r : ZMod p)⁻¹ * esym x (n - (r : ℤ))) * esym x (r : ℤ) =
      (-1 : ZMod p) ^ n * (n.factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ *
        (((n + 1 - r : ℕ) : ZMod p) * (a (n - r) * a r)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    dsimp [a]
    have e1 : (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) := by omega
    rw [e1, esym_eq_F_pow p hp5 (n - r) (by omega), esym_eq_F_pow p hp5 r (by omega)]
    have hsub : n - (n - r) = r := by omega
    rw [hsub]
    have hch_ne : (Nat.choose (n + 1) r : ZMod p) ≠ 0 :=
      zmod_choose_ne_zero p hn1_lt (by omega)
    have hr_ne : (r.factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p r (by omega)
    have hnr_ne : ((n - r).factorial : ZMod p) ≠ 0 :=
      zmod_factorial_ne_zero p (n - r) (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hn1_lt
    have hch_eq : (Nat.choose (n + 1) r : ZMod p) * (r.factorial : ZMod p) *
        ((n - r).factorial : ZMod p) * ((n + 1 - r : ℕ) : ZMod p) =
        ((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + 1 by omega)
      have hsub2 : n + 1 - r = (n - r) + 1 := by omega
      rw [hsub2, Nat.factorial_succ (n - r)] at h1
      rw [Nat.factorial_succ n] at h1
      have h2 : (n + 1).choose r * r.factorial * (n - r).factorial * (n + 1 - r) =
          (n + 1) * n.factorial := by
        rw [hsub2]; linear_combination h1
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, h2]
    have hcoeff_fac : (Nat.choose (n + 1) r : ZMod p)⁻¹ *
        ((n.factorial : ZMod p) * (r.factorial : ZMod p)⁻¹) *
        ((n.factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹) =
        (n.factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ * ((n + 1 - r : ℕ) : ZMod p) := by
      have hprod_ne : (Nat.choose (n + 1) r : ZMod p) * (r.factorial : ZMod p) *
          ((n - r).factorial : ZMod p) * ((n + 1 : ℕ) : ZMod p) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hch_ne hr_ne) hnr_ne) hn1_ne
      apply mul_left_cancel₀ hprod_ne
      calc _ = (n.factorial : ZMod p) ^ 2 * ((n + 1 : ℕ) : ZMod p) *
              ((Nat.choose (n + 1) r : ZMod p) * (Nat.choose (n + 1) r : ZMod p)⁻¹) *
              ((r.factorial : ZMod p) * (r.factorial : ZMod p)⁻¹) *
              (((n - r).factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹) := by ring
        _ = (n.factorial : ZMod p) ^ 2 * ((n + 1 : ℕ) : ZMod p) := by
              rw [mul_inv_cancel₀ hch_ne, mul_inv_cancel₀ hr_ne, mul_inv_cancel₀ hnr_ne]; ring
        _ = (n.factorial : ZMod p) * ((n + 1 - r : ℕ) : ZMod p) *
              ((Nat.choose (n + 1) r : ZMod p) * (r.factorial : ZMod p) *
                ((n - r).factorial : ZMod p)) := by
              linear_combination -(n.factorial : ZMod p) * hch_eq
        _ = _ := by
              calc _ = (Nat.choose (n + 1) r : ZMod p) * (r.factorial : ZMod p) *
                      ((n - r).factorial : ZMod p) * (n.factorial : ZMod p) *
                      ((n + 1 - r : ℕ) : ZMod p) *
                      (((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹) := by
                    rw [mul_inv_cancel₀ hn1_ne]; ring
                _ = _ := by ring
    have hsign : (-1 : ZMod p) ^ (n - r) * (-1 : ZMod p) ^ r = (-1 : ZMod p) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc ((Nat.choose (n + 1) r : ZMod p)⁻¹ *
          ((-1 : ZMod p) ^ (n - r) * (n.factorial : ZMod p) * (r.factorial : ZMod p)⁻¹ *
            ((F_poly p) ^ (n + 1)).coeff (n - r))) *
          ((-1 : ZMod p) ^ r * (n.factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹ *
            ((F_poly p) ^ (n + 1)).coeff r)
        = ((-1 : ZMod p) ^ (n - r) * (-1 : ZMod p) ^ r) *
            ((Nat.choose (n + 1) r : ZMod p)⁻¹ *
              ((n.factorial : ZMod p) * (r.factorial : ZMod p)⁻¹) *
              ((n.factorial : ZMod p) * ((n - r).factorial : ZMod p)⁻¹)) *
            (a (n - r) * a r) := by ring
      _ = _ := by rw [hsign, hcoeff_fac]; ring
  rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum]
  set S : ZMod p := ∑ r ∈ Finset.range (n + 1), ((n + 1 - r : ℕ) : ZMod p) * (a (n - r) * a r)
  have hS_refl : S = ∑ r ∈ Finset.range (n + 1), ((r + 1 : ℕ) : ZMod p) * (a (n - r) * a r) := by
    dsimp [S]
    rw [← Finset.sum_range_reflect (fun r => ((n + 1 - r : ℕ) : ZMod p) * (a (n - r) * a r)) (n + 1)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have e1 : n + 1 - 1 - r = n - r := by omega
    have e2 : n + 1 - (n - r) = r + 1 := by omega
    have e3 : n - (n - r) = r := by omega
    rw [e1, e2, e3, mul_comm (a r) (a (n - r))]
  have h2S : (2 : ZMod p) * S = 0 := by
    have hadd : S + S = ((n + 2 : ℕ) : ZMod p) * ∑ r ∈ Finset.range (n + 1), a r * a (n - r) := by
      conv_lhs => rhs; rw [hS_refl]
      dsimp [S]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have esum : ((n + 1 - r : ℕ) : ZMod p) + ((r + 1 : ℕ) : ZMod p) = ((n + 2 : ℕ) : ZMod p) := by
        have h : (n + 1 - r) + (r + 1) = n + 2 := by omega
        rw [← Nat.cast_add, h]
      calc ((n + 1 - r : ℕ) : ZMod p) * (a (n - r) * a r) +
            ((r + 1 : ℕ) : ZMod p) * (a (n - r) * a r)
          = (((n + 1 - r : ℕ) : ZMod p) + ((r + 1 : ℕ) : ZMod p)) * (a (n - r) * a r) := by ring
        _ = ((n + 2 : ℕ) : ZMod p) * (a r * a (n - r)) := by rw [esum]; ring
    have hmul : (∑ r ∈ Finset.range (n + 1), a r * a (n - r)) =
        ((F_poly p) ^ (2 * n + 2)).coeff n := by
      rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [two_mul, hadd, hmul, F_pow_2n2_coeff p hp5 hp4 n (by omega), hFn, mul_zero]
  have h20 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  rw [(mul_eq_zero.mp h2S).resolve_left h20, mul_zero]

theorem D_mod_p_eq_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp4 : p % 4 = 1)
    (hFn : (F_poly p).coeff ((p - 1) / 2) = 0) :
    (OMA.S_mo_326890.D p 1 : ZMod p) = 0 := by
  obtain ⟨c, hc⟩ := D_mod_p_eq_prod_det_LR p hp5 hp4
  rw [hc, Matrix.det_fin_two, LR_00_eq_zero p hp5 hp4 hFn, LR_01_eq_zero p hp5 hp4]
  ring

end HangLiu

end OMA326890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326890.main) := by
  intro h
  have : Fact OMA326890.p0.Prime := ⟨OMA326890.p0_prime⟩
  have h1 := (h OMA326890.p0 OMA326890.p0_prime OMA326890.p0_gt_five).1 OMA326890.p0_mod_four
  have hW : ((OMA326890.p0 : ℤ) - 1) / 4 = OMA326890.W0 := by
    norm_num [OMA326890.p0, OMA326890.W0]
  have hFn : (OMA326890.F_poly OMA326890.p0).coeff ((OMA326890.p0 - 1) / 2) = 0 :=
    OMA326890.F_coeff_n_eq_zero OMA326890.p0 OMA326890.p0_gt_five OMA326890.p0_mod_four
      (by rw [hW]; exact OMA326890.units_in_Op)
  have hD0 : (OMA.S_mo_326890.D OMA326890.p0 1 : ZMod OMA326890.p0) = 0 :=
    OMA326890.D_mod_p_eq_zero OMA326890.p0 OMA326890.p0_gt_five OMA326890.p0_mod_four hFn
  have hleg : legendreSym OMA326890.p0 (OMA.S_mo_326890.D OMA326890.p0 1) = 0 :=
    (legendreSym.eq_zero_iff OMA326890.p0 _).mpr hD0
  linarith [h1.1, hleg]
