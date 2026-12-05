import OMAReductions.R_oeis_a069837_R1

-- Step oeis-a069837.R1.H1: hypothesis H1 of reduction oeis-a069837.R1
-- Credit: @vadimloginov
-- For each n from 1 to 100 an explicit n-digit prime with digits in {2,3,5,7}.
-- Primality is proved by Pocklington certificates (entries (q, e, a): prime q, exponent e,
-- witness a) checked by kernel evaluation of a modular exponentiation that is proved correct below.
-- For n >= 37 the prime is N = A*10^g + B with A + B = 77...78, so the repunit (10^g-1)/9
-- divides N - 1 and its square exceeds N.

namespace OMA.A069837

/-- Modular exponentiation by repeated squaring, structurally recursive on a fuel argument. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

lemma order_step {r : ℕ} [Fact r.Prime] (a : ZMod r) {n q k : ℕ} (hq : q.Prime)
    (h1 : a ^ n = 1) (h2 : a ^ (n / q) ≠ 1) (hk : q ^ k ∣ n) : q ^ k ∣ r - 1 := by
  have hd : orderOf a ∣ n := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨m, hm⟩ := hd
  have hqm : ¬ q ∣ m := by
    rintro ⟨m', rfl⟩
    apply h2
    have : n / q = orderOf a * m' := by
      rw [hm, ← mul_assoc, mul_comm (orderOf a) q, mul_assoc]
      exact Nat.mul_div_cancel_left _ hq.pos
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  have hco : Nat.Coprime (q ^ k) m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  have hdo : q ^ k ∣ orderOf a := hco.dvd_of_dvd_mul_right (hm ▸ hk)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h2
    · rw [zero_pow (by omega)] at h1
      exact zero_ne_one h1
  exact hdo.trans (ZMod.orderOf_dvd_card_sub_one ha0)

/-- Pocklington criterion. -/
theorem pock (N F : ℕ) (hN : 1 < N) (hF : F ∣ N - 1) (hlt : N < F * F)
    (hw : ∀ q, q.Prime → q ∣ F → ∃ a y : ℕ, a ^ (N - 1) ≡ 1 [MOD N] ∧
      y ≡ a ^ ((N - 1) / q) [MOD N] ∧ Nat.gcd (y + (N - 1)) N = 1) : N.Prime := by
  by_contra hnp
  have hr : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hrN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  set r := N.minFac with hrdef
  have : Fact r.Prime := ⟨hr⟩
  have hFr : F ∣ r - 1 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp
    have hpF : p ∣ F := (dvd_pow_self p (by omega)).trans hpk
    obtain ⟨a, y, h1, h2, h3⟩ := hw p hp hpF
    have e1 : ((a : ZMod r)) ^ (N - 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h1.of_dvd hrN)
      simpa using this
    have e2 : ((a : ZMod r)) ^ ((N - 1) / p) ≠ 1 := by
      intro hc
      have hy : ((y : ℕ) : ZMod r) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h2.of_dvd hrN)
        simpa [hc] using this
      have hN0 : ((N : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hrN
      have hz : ((y + (N - 1) : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), hy, hN0]
        simp
      have hdv : r ∣ y + (N - 1) := (ZMod.natCast_eq_zero_iff _ _).1 hz
      have : r ∣ 1 := h3 ▸ Nat.dvd_gcd hdv hrN
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    exact order_step _ hp e1 e2 (hpk.trans hF)
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : F ≤ r - 1 := Nat.le_of_dvd hr1 hFr
  have : F * F < r * r := Nat.mul_lt_mul'' (by omega) (by omega)
  nlinarith [hsq]

/-- Certificate check: entries are `(q, e, a)`; the factored part is `F = ∏ q ^ e`. -/
def chk (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (1 < N) && decide (N < 2 ^ 400) &&
    ((N - 1) % (ws.map fun w => w.1 ^ w.2.1).prod == 0) &&
    decide (N < (ws.map fun w => w.1 ^ w.2.1).prod * (ws.map fun w => w.1 ^ w.2.1).prod) &&
    ws.all fun w => (pm N 400 w.2.2 (N - 1) 1 == 1) &&
      (Nat.gcd (pm N 400 w.2.2 ((N - 1) / w.1) 1 + (N - 1)) N == 1)

theorem chk_prime (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : chk N ws = true)
    (hp : ∀ w ∈ ws, w.1.Prime) : N.Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hN, hb⟩, hF⟩, hlt⟩, hall⟩ := h
  refine pock N _ hN (Nat.dvd_of_mod_eq_zero hF) hlt ?_
  intro q hq hqF
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hqF
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have hqw : q = w.1 := (Nat.prime_dvd_prime_iff_eq hq (hp w hw)).1 (hq.dvd_of_dvd_pow hqx)
  subst hqw
  obtain ⟨c1, c2⟩ := hall w hw
  have hlt1 : N - 1 < 2 ^ 400 := by omega
  have hlt2 : (N - 1) / w.1 < 2 ^ 400 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
  refine ⟨w.2.2, pm N 400 w.2.2 ((N - 1) / w.1) 1, ?_, ?_, ?_⟩
  · have := pm_spec N 400 w.2.2 (N - 1) 1 hlt1
    rw [c1, one_mul] at this
    exact this.symm
  · have := pm_spec N 400 w.2.2 ((N - 1) / w.1) 1 hlt2
    rw [one_mul] at this
    exact this
  · exact c2

/-- Decimal digits, structurally recursive on fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif n == 0 then [] else (n % 10) :: dg f (n / 10)

lemma dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by simpa using hn
            subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; exact hn
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ← ih _ hlt]
      have hb : (n == 0) = false := by simpa using h0
      show (bif n == 0 then [] else _) = _
      rw [hb]; rfl

def good (n p : ℕ) : Bool :=
  decide (p < 10 ^ 101) && ((dg 101 p).length == n) &&
    (dg 101 p).all fun d => d == 2 || d == 3 || d == 5 || d == 7

lemma fin (n p : ℕ) (hp : p.Prime) (h : good n p = true) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hlt, hlen⟩, hall⟩ := h
  rw [dg_eq 101 p hlt] at hlen hall
  exact ⟨p, hp, hlen, fun d hd => by simpa [or_assoc] using hall d hd⟩

theorem pr0 : Nat.Prime 2 := Nat.prime_two
theorem pr1 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 5 := by norm_num
theorem pr3 : Nat.Prime 7 := by norm_num
theorem pr4 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 13 := by norm_num
theorem pr6 : Nat.Prime 17 := by norm_num
theorem pr7 : Nat.Prime 19 := by norm_num
theorem pr8 : Nat.Prime 23 := by norm_num
theorem pr9 : Nat.Prime 29 := by norm_num
theorem pr10 : Nat.Prime 31 := by norm_num
theorem pr11 : Nat.Prime 37 := by norm_num
theorem pr12 : Nat.Prime 41 := by norm_num
theorem pr13 : Nat.Prime 43 := by norm_num
theorem pr14 : Nat.Prime 47 := by norm_num
theorem pr15 : Nat.Prime 53 := by norm_num
theorem pr16 : Nat.Prime 59 := by norm_num
theorem pr17 : Nat.Prime 61 := by norm_num
theorem pr18 : Nat.Prime 67 := by norm_num
theorem pr19 : Nat.Prime 73 := by norm_num
theorem pr20 : Nat.Prime 83 := by norm_num
theorem pr21 : Nat.Prime 101 := by norm_num
theorem pr22 : Nat.Prime 103 := by norm_num
theorem pr23 : Nat.Prime 113 := by norm_num
theorem pr24 : Nat.Prime 127 := by norm_num
theorem pr25 : Nat.Prime 131 := by norm_num
theorem pr26 : Nat.Prime 137 := by norm_num
theorem pr27 : Nat.Prime 139 := by norm_num
theorem pr28 : Nat.Prime 167 := by norm_num
theorem pr29 : Nat.Prime 173 := by norm_num
theorem pr30 : Nat.Prime 179 := by norm_num
theorem pr31 : Nat.Prime 191 := by norm_num
theorem pr32 : Nat.Prime 193 := by norm_num
theorem pr33 : Nat.Prime 199 := by norm_num
theorem pr34 : Nat.Prime 211 := by norm_num
theorem pr35 : Nat.Prime 223 := by norm_num
theorem pr36 : Nat.Prime 229 := by norm_num
theorem pr37 : Nat.Prime 233 := by norm_num
theorem pr38 : Nat.Prime 239 := by norm_num
theorem pr39 : Nat.Prime 241 := by norm_num
theorem pr40 : Nat.Prime 251 := by norm_num
theorem pr41 : Nat.Prime 271 := by norm_num
theorem pr42 : Nat.Prime 277 := by norm_num
theorem pr43 : Nat.Prime 281 := by norm_num
theorem pr44 : Nat.Prime 283 := by norm_num
theorem pr45 : Nat.Prime 307 := by norm_num
theorem pr46 : Nat.Prime 311 := by norm_num
theorem pr47 : Nat.Prime 313 := by norm_num
theorem pr48 : Nat.Prime 337 := by norm_num
theorem pr49 : Nat.Prime 353 := by norm_num
theorem pr50 : Nat.Prime 359 := by norm_num
theorem pr51 : Nat.Prime 379 := by norm_num
theorem pr52 : Nat.Prime 389 := by norm_num
theorem pr53 : Nat.Prime 433 :=
  chk_prime _ [(3, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr1])
theorem pr54 : Nat.Prime 443 :=
  chk_prime _ [(17, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr5])
private def w0 : List (ℕ × ℕ × ℕ) := [(83, 1, 2)]
private lemma p0 : ∀ x ∈ w0, x.1.Prime := by
    intro w hw
    simp only [w0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr20]
private lemma c0 (N : ℕ) (h : chk N w0 = true) : N.Prime := chk_prime _ _ h p0
theorem pr55 : Nat.Prime 499 :=
  c0 _ (by decide +kernel)
theorem pr56 : Nat.Prime 547 :=
  chk_prime _ [(13, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr3])
theorem pr57 : Nat.Prime 563 :=
  chk_prime _ [(281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr43])
theorem pr58 : Nat.Prime 601 :=
  chk_prime _ [(5, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr2])
theorem pr59 : Nat.Prime 691 :=
  chk_prime _ [(23, 1, 2), (5, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr2])
private def w1 : List (ℕ × ℕ × ℕ) := [(61, 1, 2)]
private lemma p1 : ∀ x ∈ w1, x.1.Prime := by
    intro w hw
    simp only [w1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr17]
private lemma c1 (N : ℕ) (h : chk N w1 = true) : N.Prime := chk_prime _ _ h p1
theorem pr60 : Nat.Prime 733 :=
  c1 _ (by decide +kernel)
theorem pr61 : Nat.Prime 739 :=
  chk_prime _ [(41, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr12])
theorem pr62 : Nat.Prime 919 :=
  chk_prime _ [(3, 3, 5), (17, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr1, pr6])
theorem pr63 : Nat.Prime 977 :=
  c1 _ (by decide +kernel)
theorem pr64 : Nat.Prime 1009 :=
  chk_prime _ [(2, 4, 11), (3, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr1])
theorem pr65 : Nat.Prime 1033 :=
  chk_prime _ [(43, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr13])
theorem pr66 : Nat.Prime 1109 :=
  chk_prime _ [(277, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr42])
theorem pr67 : Nat.Prime 1229 :=
  chk_prime _ [(307, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr45])
private def w2 : List (ℕ × ℕ × ℕ) := [(7, 3, 2)]
private lemma p2 : ∀ x ∈ w2, x.1.Prime := by
    intro w hw
    simp only [w2, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr3]
private lemma c2 (N : ℕ) (h : chk N w2 = true) : N.Prime := chk_prime _ _ h p2
theorem pr68 : Nat.Prime 1373 :=
  c2 _ (by decide +kernel)
theorem pr69 : Nat.Prime 1699 :=
  chk_prime _ [(283, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr44])
theorem pr70 : Nat.Prime 1733 :=
  chk_prime _ [(433, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr53])
theorem pr71 : Nat.Prime 1933 :=
  chk_prime _ [(23, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr3])
theorem pr72 : Nat.Prime 1997 :=
  chk_prime _ [(499, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr55])
theorem pr73 : Nat.Prime 2161 :=
  chk_prime _ [(3, 3, 2), (2, 4, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr1, pr0])
theorem pr74 : Nat.Prime 2539 :=
  chk_prime _ [(47, 1, 2), (3, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr14, pr1])
theorem pr75 : Nat.Prime 2591 :=
  chk_prime _ [(37, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr3])
theorem pr76 : Nat.Prime 2689 :=
  chk_prime _ [(2, 7, 13)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr77 : Nat.Prime 2833 :=
  chk_prime _ [(59, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr16])
theorem pr78 : Nat.Prime 2843 :=
  chk_prime _ [(7, 2, 2), (29, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr3, pr9])
private def w3 : List (ℕ × ℕ × ℕ) := [(131, 1, 2)]
private lemma p3 : ∀ x ∈ w3, x.1.Prime := by
    intro w hw
    simp only [w3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr25]
private lemma c3 (N : ℕ) (h : chk N w3 = true) : N.Prime := chk_prime _ _ h p3
theorem pr79 : Nat.Prime 3407 :=
  c3 _ (by decide +kernel)
theorem pr80 : Nat.Prime 3461 :=
  chk_prime _ [(173, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr29])
theorem pr81 : Nat.Prime 3541 :=
  chk_prime _ [(59, 1, 2), (5, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr16, pr2])
theorem pr82 : Nat.Prime 3607 :=
  chk_prime _ [(601, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr58])
theorem pr83 : Nat.Prime 3701 :=
  chk_prime _ [(37, 1, 2), (5, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr2])
theorem pr84 : Nat.Prime 4441 :=
  chk_prime _ [(37, 1, 2), (2, 3, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr0])
theorem pr85 : Nat.Prime 4649 :=
  c0 _ (by decide +kernel)
theorem pr86 : Nat.Prime 5009 :=
  chk_prime _ [(313, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr47])
theorem pr87 : Nat.Prime 5413 :=
  chk_prime _ [(41, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr12, pr4])
theorem pr88 : Nat.Prime 5471 :=
  chk_prime _ [(547, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr56])
theorem pr89 : Nat.Prime 5503 :=
  c3 _ (by decide +kernel)
theorem pr90 : Nat.Prime 5791 :=
  chk_prime _ [(193, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr32])
theorem pr91 : Nat.Prime 6203 :=
  chk_prime _ [(443, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr54])
theorem pr92 : Nat.Prime 6299 :=
  chk_prime _ [(67, 1, 2), (47, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr18, pr14])
theorem pr93 : Nat.Prime 7253 :=
  chk_prime _ [(7, 2, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr3, pr11])
theorem pr94 : Nat.Prime 8009 :=
  chk_prime _ [(13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr4])
theorem pr95 : Nat.Prime 8087 :=
  chk_prime _ [(311, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr46])
theorem pr96 : Nat.Prime 9091 :=
  chk_prime _ [(101, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr21])
theorem pr97 : Nat.Prime 9109 :=
  chk_prime _ [(23, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr4])
theorem pr98 : Nat.Prime 9901 :=
  chk_prime _ [(5, 2, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr2, pr4])
theorem pr99 : Nat.Prime 10399 :=
  chk_prime _ [(1733, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr70])
theorem pr100 : Nat.Prime 12109 :=
  chk_prime _ [(1009, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr64])
theorem pr101 : Nat.Prime 13963 :=
  chk_prime _ [(179, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr30])
theorem pr102 : Nat.Prime 19963 :=
  chk_prime _ [(1109, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr66])
theorem pr103 : Nat.Prime 20443 :=
  chk_prime _ [(3407, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr79])
theorem pr104 : Nat.Prime 25391 :=
  chk_prime _ [(2539, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr74])
theorem pr105 : Nat.Prime 25577 :=
  chk_prime _ [(139, 1, 2), (23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr27, pr8])
theorem pr106 : Nat.Prime 27961 :=
  chk_prime _ [(233, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr37])
theorem pr107 : Nat.Prime 29033 :=
  chk_prime _ [(191, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr31])
theorem pr108 : Nat.Prime 32353 :=
  chk_prime _ [(337, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr48])
theorem pr109 : Nat.Prime 36161 :=
  chk_prime _ [(113, 1, 2), (2, 6, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr23, pr0])
theorem pr110 : Nat.Prime 45953 :=
  chk_prime _ [(359, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr50])
theorem pr111 : Nat.Prime 52579 :=
  chk_prime _ [(127, 1, 2), (23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr24, pr8])
theorem pr112 : Nat.Prime 64237 :=
  chk_prime _ [(101, 1, 2), (53, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr21, pr15])
theorem pr113 : Nat.Prime 68903 :=
  chk_prime _ [(733, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr60])
theorem pr114 : Nat.Prime 77023 :=
  chk_prime _ [(389, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr52])
theorem pr115 : Nat.Prime 84481 :=
  chk_prime _ [(2, 9, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr116 : Nat.Prime 89867 :=
  c2 _ (by decide +kernel)
theorem pr117 : Nat.Prime 111871 :=
  chk_prime _ [(113, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr23, pr4])
theorem pr118 : Nat.Prime 117241 :=
  chk_prime _ [(977, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr63])
theorem pr119 : Nat.Prime 184351 :=
  chk_prime _ [(1229, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr67])
theorem pr120 : Nat.Prime 196271 :=
  chk_prime _ [(1033, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr65])
theorem pr121 : Nat.Prime 216967 :=
  chk_prime _ [(36161, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr109])
theorem pr122 : Nat.Prime 227431 :=
  chk_prime _ [(19, 2, 2), (3, 2, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr7, pr1])
theorem pr123 : Nat.Prime 253733 :=
  chk_prime _ [(277, 1, 2), (229, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr42, pr36])
theorem pr124 : Nat.Prime 333667 :=
  chk_prime _ [(167, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr28, pr11])
theorem pr125 : Nat.Prime 337081 :=
  chk_prime _ [(53, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr15])
theorem pr126 : Nat.Prime 357559 :=
  chk_prime _ [(2591, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr75])
theorem pr127 : Nat.Prime 376891 :=
  chk_prime _ [(739, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr61])
theorem pr128 : Nat.Prime 414779 :=
  chk_prime _ [(53, 1, 2), (43, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr15, pr13])
theorem pr129 : Nat.Prime 459691 :=
  chk_prime _ [(199, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr33, pr4])
theorem pr130 : Nat.Prime 471281 :=
  chk_prime _ [(137, 1, 2), (43, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr26, pr13])
theorem pr131 : Nat.Prime 541301 :=
  chk_prime _ [(5413, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr87])
theorem pr132 : Nat.Prime 620731 :=
  chk_prime _ [(11, 2, 2), (3, 3, 11)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr4, pr1])
theorem pr133 : Nat.Prime 696793 :=
  chk_prime _ [(29033, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr107])
theorem pr134 : Nat.Prime 909091 :=
  chk_prime _ [(37, 1, 2), (3, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr1])
theorem pr135 : Nat.Prime 975521 :=
  chk_prime _ [(67, 1, 2), (2, 5, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr18, pr0])
theorem pr136 : Nat.Prime 1082603 :=
  chk_prime _ [(541301, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr131])
theorem pr137 : Nat.Prime 2355253 :=
  chk_prime _ [(196271, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr120])
theorem pr138 : Nat.Prime 2906161 :=
  chk_prime _ [(12109, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr100])
theorem pr139 : Nat.Prime 3930463 :=
  chk_prime _ [(3701, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr83])
theorem pr140 : Nat.Prime 4147019 :=
  chk_prime _ [(5471, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr88])
theorem pr141 : Nat.Prime 4188901 :=
  chk_prime _ [(13963, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr101])
theorem pr142 : Nat.Prime 4961017 :=
  chk_prime _ [(68903, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr113])
theorem pr143 : Nat.Prime 5882353 :=
  chk_prime _ [(61, 1, 2), (7, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr17, pr3])
theorem pr144 : Nat.Prime 9833119 :=
  chk_prime _ [(5791, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr90])
theorem pr145 : Nat.Prime 10838689 :=
  chk_prime _ [(127, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr24])
theorem pr146 : Nat.Prime 21859679 :=
  chk_prime _ [(376891, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr127])
theorem pr147 : Nat.Prime 22273891 :=
  chk_prime _ [(1699, 1, 2), (23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr69, pr8])
theorem pr148 : Nat.Prime 23355257 :=
  chk_prime _ [(8087, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr95])
theorem pr149 : Nat.Prime 24538903 :=
  chk_prime _ [(45953, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr110])
theorem pr150 : Nat.Prime 27291721 :=
  chk_prime _ [(227431, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr122])
theorem pr151 : Nat.Prime 31348907 :=
  chk_prime _ [(1997, 1, 2), (167, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr72, pr28])
theorem pr152 : Nat.Prime 32052479 :=
  chk_prime _ [(696793, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr133])
theorem pr153 : Nat.Prime 39526741 :=
  chk_prime _ [(19963, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr102])
theorem pr154 : Nat.Prime 99990001 :=
  chk_prime _ [(5, 4, 2), (101, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr2, pr21])
theorem pr155 : Nat.Prime 116595023 :=
  chk_prime _ [(8009, 1, 2), (251, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr94, pr40])
theorem pr156 : Nat.Prime 117425237 :=
  chk_prime _ [(64237, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr112])
theorem pr157 : Nat.Prime 133643347 :=
  chk_prime _ [(22273891, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr147])
theorem pr158 : Nat.Prime 153476809 :=
  chk_prime _ [(379, 1, 2), (359, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr51, pr50])
theorem pr159 : Nat.Prime 188093443 :=
  chk_prime _ [(31348907, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr151])
theorem pr160 : Nat.Prime 214062841 :=
  chk_prime _ [(251, 1, 2), (103, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr40, pr22])
theorem pr161 : Nat.Prime 237444089 :=
  chk_prime _ [(184351, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr119])
theorem pr162 : Nat.Prime 246851303 :=
  chk_prime _ [(25391, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr104])
theorem pr163 : Nat.Prime 424519339 :=
  chk_prime _ [(20443, 1, 2), (3461, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr103, pr80])
theorem pr164 : Nat.Prime 599101511 :=
  chk_prime _ [(117241, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr118])
theorem pr165 : Nat.Prime 752373773 :=
  chk_prime _ [(188093443, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr159])
theorem pr166 : Nat.Prime 2616616763 :=
  chk_prime _ [(357559, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr126])
theorem pr167 : Nat.Prime 5060041711 :=
  chk_prime _ [(5009, 1, 2), (223, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr86, pr35])
theorem pr168 : Nat.Prime 5233233527 :=
  chk_prime _ [(2616616763, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr166])
theorem pr169 : Nat.Prime 13961358913 :=
  chk_prime _ [(25577, 1, 2), (2843, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr105, pr78])
theorem pr170 : Nat.Prime 52552772257 :=
  chk_prime _ [(1373, 1, 2), (691, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr68, pr59])
theorem pr171 : Nat.Prime 77838356731 :=
  chk_prime _ [(4961017, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr142])
theorem pr172 : Nat.Prime 81694916713 :=
  chk_prime _ [(919, 1, 2), (563, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr62, pr57])
theorem pr173 : Nat.Prime 149697672101 :=
  chk_prime _ [(337081, 1, 2), (4441, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr125, pr84])
theorem pr174 : Nat.Prime 222232373273 :=
  chk_prime _ [(2833, 1, 2), (389, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr77, pr52])
theorem pr175 : Nat.Prime 325300114171 :=
  chk_prime _ [(116595023, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr155])
theorem pr176 : Nat.Prime 393407692897 :=
  chk_prime _ [(24538903, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr149])
theorem pr177 : Nat.Prime 486246699677 :=
  chk_prime _ [(21859679, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr146])
theorem pr178 : Nat.Prime 490169500279 :=
  chk_prime _ [(81694916713, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr172])
theorem pr179 : Nat.Prime 685217896063 :=
  chk_prime _ [(32052479, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr152])
theorem pr180 : Nat.Prime 999999000001 :=
  chk_prime _ [(5, 6, 2), (2, 6, 17)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr2, pr0])
theorem pr181 : Nat.Prime 1483080743311 :=
  chk_prime _ [(117425237, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr156])
theorem pr182 : Nat.Prime 2525357527573 :=
  chk_prime _ [(27291721, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr150])
theorem pr183 : Nat.Prime 3230518126943 :=
  chk_prime _ [(84481, 1, 2), (9109, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr115, pr97])
theorem pr184 : Nat.Prime 10963486337009 :=
  chk_prime _ [(685217896063, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr179])
theorem pr185 : Nat.Prime 18165381074761 :=
  chk_prime _ [(89867, 1, 2), (3607, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr116, pr82])
theorem pr186 : Nat.Prime 23557575522773 :=
  chk_prime _ [(1082603, 1, 2), (6203, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr136, pr91])
theorem pr187 : Nat.Prime 26695453379599 :=
  chk_prime _ [(1483080743311, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr181])
theorem pr188 : Nat.Prime 575375523522557 :=
  chk_prime _ [(13961358913, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr169])
theorem pr189 : Nat.Prime 745517070916613 :=
  chk_prime _ [(10963486337009, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr184])
theorem pr190 : Nat.Prime 3232757723273537 :=
  chk_prime _ [(111871, 1, 2), (6299, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr117, pr92])
theorem pr191 : Nat.Prime 3305172303511723 :=
  chk_prime _ [(77838356731, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr171])
theorem pr192 : Nat.Prime 4653942684594829 :=
  chk_prime _ [(424519339, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr163])
theorem pr193 : Nat.Prime 9999999900000001 :=
  chk_prime _ [(5, 8, 2), (2, 8, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr2, pr0])
theorem pr194 : Nat.Prime 20837616067958159 :=
  chk_prime _ [(486246699677, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr177])
theorem pr195 : Nat.Prime 59287040678224981 :=
  chk_prime _ [(133643347, 1, 2), (10399, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr157, pr99])
theorem pr196 : Nat.Prime 77533775375327753 :=
  chk_prime _ [(745517070916613, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr189])
theorem pr197 : Nat.Prime 89835606094007387 :=
  chk_prime _ [(5060041711, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr167])
theorem pr198 : Nat.Prime 223252573532575753 :=
  chk_prime _ [(153476809, 1, 2), (11, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr158, pr4])
theorem pr199 : Nat.Prime 232439943579746341 :=
  chk_prime _ [(325300114171, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr175])
theorem pr200 : Nat.Prime 321582219458562229 :=
  chk_prime _ [(214062841, 1, 2), (216967, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr160, pr121])
theorem pr201 : Nat.Prime 1723778815627466629 :=
  chk_prime _ [(26695453379599, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr187])
theorem pr202 : Nat.Prime 7322755757333355277 :=
  chk_prime _ [(18165381074761, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr185])
theorem pr203 : Nat.Prime 15435946534010986993 :=
  chk_prime _ [(321582219458562229, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr200])
theorem pr204 : Nat.Prime 15699436974601976053 :=
  chk_prime _ [(490169500279, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr178])
theorem pr205 : Nat.Prime 52223727257775737353 :=
  chk_prime _ [(9833119, 1, 2), (5503, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr144, pr89])
theorem pr206 : Nat.Prime 333525773522253323377 :=
  chk_prime _ [(393407692897, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr176])
theorem pr207 : Nat.Prime 2753235775775232373753 :=
  chk_prime _ [(149697672101, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr173])
theorem pr208 : Nat.Prime 33753572777753522257273 :=
  chk_prime _ [(3230518126943, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr183])
theorem pr209 : Nat.Prime 100358955407342610903653 :=
  chk_prime _ [(246851303, 1, 2), (620731, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr162, pr132])
theorem pr210 : Nat.Prime 352353753235552337335723 :=
  chk_prime _ [(89835606094007387, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr197])
theorem pr211 : Nat.Prime 793710350942324033149291 :=
  chk_prime _ [(232439943579746341, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr199])
theorem pr212 : Nat.Prime 4676032727049084655666961 :=
  chk_prime _ [(20837616067958159, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr194])
theorem pr213 : Nat.Prime 5223537277732272527723353 :=
  chk_prime _ [(4653942684594829, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr192])
theorem pr214 : Nat.Prime 72377732733553725223253237 :=
  chk_prime _ [(15699436974601976053, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr204])
theorem pr215 : Nat.Prime 323557272233272577553377273 :=
  chk_prime _ [(100358955407342610903653, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr209])
theorem pr216 : Nat.Prime 5323352377775523555327533233 :=
  chk_prime _ [(471281, 1, 2), (414779, 1, 2), (17, 4, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr130, pr128, pr6])
theorem pr217 : Nat.Prime 13057365685330673955497689327 :=
  chk_prime _ [(15435946534010986993, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr203])
theorem pr218 : Nat.Prime 32237537572332727333372552357 :=
  chk_prime _ [(3930463, 1, 2), (975521, 1, 2), (77023, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr139, pr135, pr114])
theorem pr219 : Nat.Prime 357577277727255732573352222757 :=
  chk_prime _ [(599101511, 1, 2), (237444089, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr164, pr161])
theorem pr220 : Nat.Prime 2275253527353252375357353532557 :=
  chk_prime _ [(3305172303511723, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr191])
theorem pr221 : Nat.Prime 23552232357777233237522337327527 :=
  chk_prime _ [(793710350942324033149291, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr211])
theorem pr222 : Nat.Prime 275353727572253252373535272527777 :=
  chk_prime _ [(13057365685330673955497689327, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr217])
theorem pr223 : Nat.Prime 2332572535575777237575522335337723 :=
  chk_prime _ [(4676032727049084655666961, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr212])
theorem pr224 : Nat.Prime 3723901805187111078272408121666989 :=
  chk_prime _ [(59287040678224981, 1, 2), (4147019, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr195, pr140])
theorem pr225 : Nat.Prime 19318063433383083833331880631814439 :=
  chk_prime _ [(1723778815627466629, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr201])
theorem pr226 : Nat.Prime 77272253733532335333327522527257757 :=
  chk_prime _ [(19318063433383083833331880631814439, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr225])
theorem pr227 : Nat.Prime 253225322752723553322523752273355253 :=
  chk_prime _ [(3723901805187111078272408121666989, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr224])
private def w4 : List (ℕ × ℕ × ℕ) := [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2)]
private lemma p4 : ∀ x ∈ w4, x.1.Prime := by
    intro w hw
    simp only [w4, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11]
private lemma c4 (N : ℕ) (h : chk N w4 = true) : N.Prime := chk_prime _ _ h p4
theorem pr228 : Nat.Prime 2225555552525777777777775552222225253 :=
  c4 _ (by decide +kernel)
theorem pr229 : Nat.Prime 52225525225555777777777725552252552223 :=
  c4 _ (by decide +kernel)
theorem pr230 : Nat.Prime 252225222252225777777777525552555525553 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11])
private def w5 : List (ℕ × ℕ × ℕ) := [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 2)]
private lemma p5 : ∀ x ∈ w5, x.1.Prime := by
    intro w hw
    simp only [w5, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5]
private lemma c5 (N : ℕ) (h : chk N w5 = true) : N.Prime := chk_prime _ _ h p5
theorem pr231 : Nat.Prime 5522225552252525777777772255552225525253 :=
  c5 _ (by decide +kernel)
theorem pr232 : Nat.Prime 55252222555225525777777722525555222552253 :=
  c5 _ (by decide +kernel)
theorem pr233 : Nat.Prime 525522252222225255777777252255525555552523 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 3), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5, pr4])
theorem pr234 : Nat.Prime 2525255252222225255777775252522525555552523 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5, pr4])
theorem pr235 : Nat.Prime 25525552222252222525777752252225555525555253 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5, pr4])
theorem pr236 : Nat.Prime 552525255552555225225777225252522225222552553 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5, pr4, pr3])
theorem pr237 : Nat.Prime 2555222522255522555555775222555255522255222223 :=
  chk_prime _ [(99990001, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 2), (3, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr154, pr98, pr26, pr21, pr19, pr11, pr5, pr4, pr3, pr1])
private def w6 : List (ℕ × ℕ × ℕ) := [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2)]
private lemma p6 : ∀ x ∈ w6, x.1.Prime := by
    intro w hw
    simp only [w6, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11]
private lemma c6 (N : ℕ) (h : chk N w6 = true) : N.Prime := chk_prime _ _ h p6
theorem pr238 : Nat.Prime 55552555225555525777777777777722225222552222253 :=
  c6 _ (by decide +kernel)
theorem pr239 : Nat.Prime 522522255222552225777777777777255255522555225553 :=
  c6 _ (by decide +kernel)
private def w7 : List (ℕ × ℕ × ℕ) := [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2)]
private lemma p7 : ∀ x ∈ w7, x.1.Prime := by
    intro w hw
    simp only [w7, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10]
private lemma c7 (N : ℕ) (h : chk N w7 = true) : N.Prime := chk_prime _ _ h p7
theorem pr240 : Nat.Prime 2555525255255525525777777777775222252522522252253 :=
  c7 _ (by decide +kernel)
theorem pr241 : Nat.Prime 25555222252555552555777777777752222555525222225223 :=
  c7 _ (by decide +kernel)
theorem pr242 : Nat.Prime 222252525525525555555777777777555525252252252222223 :=
  c7 _ (by decide +kernel)
private def w8 : List (ℕ × ℕ × ℕ) := [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2), (13, 1, 2)]
private lemma p8 : ∀ x ∈ w8, x.1.Prime := by
    intro w hw
    simp only [w8, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10, pr5]
private lemma c8 (N : ℕ) (h : chk N w8 = true) : N.Prime := chk_prime _ _ h p8
theorem pr243 : Nat.Prime 2252225555555522225555777777775525552222222255552223 :=
  c8 _ (by decide +kernel)
theorem pr244 : Nat.Prime 25255222552522222552525777777752522555225255555225253 :=
  c8 _ (by decide +kernel)
private def w9 : List (ℕ × ℕ × ℕ) := [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2), (13, 1, 2), (11, 1, 2)]
private lemma p9 : ∀ x ∈ w9, x.1.Prime := by
    intro w hw
    simp only [w9, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10, pr5, pr4]
private lemma c9 (N : ℕ) (h : chk N w9 = true) : N.Prime := chk_prime _ _ h p9
theorem pr245 : Nat.Prime 552225552252522552225225777777225552225525255225552553 :=
  c9 _ (by decide +kernel)
theorem pr246 : Nat.Prime 2525552222522552552522255777775252225555255225225255523 :=
  c9 _ (by decide +kernel)
theorem pr247 : Nat.Prime 55552552252252525255525525777722225225525525252522252253 :=
  chk_prime _ [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10, pr5, pr4, pr3])
theorem pr248 : Nat.Prime 222222255525255552255552525777555555522252522225522225253 :=
  chk_prime _ [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2), (13, 1, 2), (11, 1, 3), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10, pr5, pr4, pr3])
theorem pr249 : Nat.Prime 5225255525255552555552225255772552522252522225222225552523 :=
  chk_prime _ [(2906161, 1, 2), (9091, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (41, 1, 2), (37, 1, 2), (31, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 2), (3, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr138, pr96, pr73, pr41, pr39, pr34, pr12, pr11, pr10, pr5, pr4, pr3, pr1])
private def w10 : List (ℕ × ℕ × ℕ) := [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2)]
private lemma p10 : ∀ x ∈ w10, x.1.Prime := by
    intro w hw
    simp only [w10, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11]
private lemma c10 (N : ℕ) (h : chk N w10 = true) : N.Prime := chk_prime _ _ h p10
theorem pr250 : Nat.Prime 25222222222252555225255777777777777752555555555525222552523 :=
  c10 _ (by decide +kernel)
theorem pr251 : Nat.Prime 222525525552252522225255777777777777555252252225525255552523 :=
  c10 _ (by decide +kernel)
private def w11 : List (ℕ × ℕ × ℕ) := [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2)]
private lemma p11 : ∀ x ∈ w11, x.1.Prime := by
    intro w hw
    simp only [w11, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7]
private lemma c11 (N : ℕ) (h : chk N w11 = true) : N.Prime := chk_prime _ _ h p11
theorem pr252 : Nat.Prime 5255525222522255555522555777777777772522252555255522222255223 :=
  c11 _ (by decide +kernel)
theorem pr253 : Nat.Prime 55525225552222522555252555777777777722252552225555255222525223 :=
  c11 _ (by decide +kernel)
theorem pr254 : Nat.Prime 525252552522222225522555225777777777252525225255555552255222553 :=
  chk_prime _ [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5])
theorem pr255 : Nat.Prime 5255522225555252522525225555777777772522255552222525255252552223 :=
  chk_prime _ [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5])
private def w12 : List (ℕ × ℕ × ℕ) := [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 2), (11, 1, 2)]
private lemma p12 : ∀ x ∈ w12, x.1.Prime := by
    intro w hw
    simp only [w12, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5, pr4]
private lemma c12 (N : ℕ) (h : chk N w12 = true) : N.Prime := chk_prime _ _ h p12
theorem pr256 : Nat.Prime 52225255555222522552252222255777777725552522222555255225525555523 :=
  c12 _ (by decide +kernel)
theorem pr257 : Nat.Prime 225525522522252222525525525255777777552252255255525555252252252523 :=
  c12 _ (by decide +kernel)
private def w13 : List (ℕ × ℕ × ℕ) := [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 2), (11, 1, 2), (3, 2, 2)]
private lemma p13 : ∀ x ∈ w13, x.1.Prime := by
    intro w hw
    simp only [w13, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5, pr4, pr1]
private lemma c13 (N : ℕ) (h : chk N w13 = true) : N.Prime := chk_prime _ _ h p13
theorem pr258 : Nat.Prime 5222222552522222255525555225255777772555555225255555522252222552523 :=
  c13 _ (by decide +kernel)
theorem pr259 : Nat.Prime 52555255222525552525225555255555777725222522555252225252552222522223 :=
  c13 _ (by decide +kernel)
theorem pr260 : Nat.Prime 252255252525555555252522225252555777525522525252222222525255552525223 :=
  chk_prime _ [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 2), (11, 1, 2), (3, 2, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5, pr4, pr1, pr3])
theorem pr261 : Nat.Prime 5555255522222525225552222552225555772222522255555252552225555225552223 :=
  chk_prime _ [(999999000001, 1, 2), (333667, 1, 2), (52579, 1, 2), (9901, 1, 2), (101, 1, 2), (37, 1, 2), (19, 1, 2), (13, 1, 2), (11, 1, 2), (3, 2, 3), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr180, pr124, pr111, pr98, pr21, pr11, pr7, pr5, pr4, pr1, pr3])
theorem pr262 : Nat.Prime 52552552252522252555552252225777777777777725225225525255525222225525553 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 3), (43, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13])
private def w14 : List (ℕ × ℕ × ℕ) := [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 2), (43, 1, 2)]
private lemma p14 : ∀ x ∈ w14, x.1.Prime := by
    intro w hw
    simp only [w14, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13]
private lemma c14 (N : ℕ) (h : chk N w14 = true) : N.Prime := chk_prime _ _ h p14
theorem pr263 : Nat.Prime 222552552525552522525555555255777777777777555225225252225255252222222523 :=
  c14 _ (by decide +kernel)
theorem pr264 : Nat.Prime 2522522525555552252252555252525777777777775255255252222225525525222525253 :=
  c14 _ (by decide +kernel)
theorem pr265 : Nat.Prime 22252555255522522222522525222525777777777755525222522255255555255252555253 :=
  c14 _ (by decide +kernel)
private def w15 : List (ℕ × ℕ × ℕ) := [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 2), (43, 1, 2), (37, 1, 2)]
private lemma p15 : ∀ x ∈ w15, x.1.Prime := by
    intro w hw
    simp only [w15, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11]
private lemma c15 (N : ℕ) (h : chk N w15 = true) : N.Prime := chk_prime _ _ h p15
theorem pr266 : Nat.Prime 225222525552222225255222222255525777777777552555252225555552522555555522253 :=
  c15 _ (by decide +kernel)
theorem pr267 : Nat.Prime 5255555225552522222225555522252225777777772522222552225255555552222255525553 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 3), (43, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11])
theorem pr268 : Nat.Prime 22522225222255525225255252525555255777777755255552555522252552522525252222523 :=
  c15 _ (by decide +kernel)
theorem pr269 : Nat.Prime 522552525255222552525222255522552525777777255225252522555225252555522255225253 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 2), (43, 1, 2), (37, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11, pr5])
theorem pr270 : Nat.Prime 2255555555522525522555252225525255225777775522222222255252255222525552252522553 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 3), (43, 1, 2), (37, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11, pr5])
theorem pr271 : Nat.Prime 52525525552555225255252255252225252525777725252252225222552522525522525552525253 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 5), (43, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11, pr5, pr4])
theorem pr272 : Nat.Prime 525255252555222522522255522252252225255777252522525222555255255522255525525552523 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 2), (43, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11, pr5, pr4])
theorem pr273 : Nat.Prime 5552252255522255555525252552225225555225772225525522255522222252525225552552222553 :=
  chk_prime _ [(10838689, 1, 2), (909091, 1, 2), (459691, 1, 2), (4649, 1, 2), (2689, 1, 2), (1933, 1, 2), (239, 1, 2), (127, 1, 2), (7, 2, 2), (43, 1, 2), (37, 1, 2), (13, 1, 2), (11, 1, 2), (3, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr145, pr134, pr129, pr85, pr76, pr71, pr38, pr24, pr3, pr13, pr11, pr5, pr4, pr1])
private def w16 : List (ℕ × ℕ × ℕ) := [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2)]
private lemma p16 : ∀ x ∈ w16, x.1.Prime := by
    intro w hw
    simp only [w16, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11]
private lemma c16 (N : ℕ) (h : chk N w16 = true) : N.Prime := chk_prime _ _ h p16
theorem pr274 : Nat.Prime 22522522225552522255552525255525525777777777777755255255552225255522225252522252253 :=
  c16 _ (by decide +kernel)
theorem pr275 : Nat.Prime 225225555555222555522255555225255255777777777777552552222222555222255522222552522523 :=
  c16 _ (by decide +kernel)
private def w17 : List (ℕ × ℕ × ℕ) := [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (17, 1, 2)]
private lemma p17 : ∀ x ∈ w17, x.1.Prime := by
    intro w hw
    simp only [w17, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11, pr6]
private lemma c17 (N : ℕ) (h : chk N w17 = true) : N.Prime := chk_prime _ _ h p17
theorem pr276 : Nat.Prime 5252522525225552552225255555255225255777777777772525255252552225225552522222522552523 :=
  c17 _ (by decide +kernel)
theorem pr277 : Nat.Prime 22255255555255225252222222525525255255777777777755522522222522552525555555252252522523 :=
  c17 _ (by decide +kernel)
theorem pr278 : Nat.Prime 222522252555555525555222222255522555555777777777555255525222222252222555555522255222223 :=
  c17 _ (by decide +kernel)
private def w18 : List (ℕ × ℕ × ℕ) := [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (17, 1, 2), (13, 1, 2)]
private lemma p18 : ∀ x ∈ w18, x.1.Prime := by
    intro w hw
    simp only [w18, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11, pr6, pr5]
private lemma c18 (N : ℕ) (h : chk N w18 = true) : N.Prime := chk_prime _ _ h p18
theorem pr279 : Nat.Prime 5255555255225252522552225552222525525255777777772522222522552525255225552225555252252523 :=
  c18 _ (by decide +kernel)
theorem pr280 : Nat.Prime 22255255222552522522522555522525222525255777777755522522555225255255255222255252555252523 :=
  c18 _ (by decide +kernel)
private def w19 : List (ℕ × ℕ × ℕ) := [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (17, 1, 2), (13, 1, 3), (11, 1, 2)]
private lemma p19 : ∀ x ∈ w19, x.1.Prime := by
    intro w hw
    simp only [w19, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11, pr6, pr5, pr4]
private lemma c19 (N : ℕ) (h : chk N w19 = true) : N.Prime := chk_prime _ _ h p19
theorem pr281 : Nat.Prime 255555525255552552252225252522525225225525777777522222252522225225525552525255252552552253 :=
  c19 _ (by decide +kernel)
theorem pr282 : Nat.Prime 2255525525222525255552525525222255255252255777775522252252555252522225252252555522522525523 :=
  c19 _ (by decide +kernel)
private def w20 : List (ℕ × ℕ × ℕ) := [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (17, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 2)]
private lemma p20 : ∀ x ∈ w20, x.1.Prime := by
    intro w hw
    simp only [w20, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11, pr6, pr5, pr4, pr3]
private lemma c20 (N : ℕ) (h : chk N w20 = true) : N.Prime := chk_prime _ _ h p20
theorem pr283 : Nat.Prime 52552522252255522552522525525552522555222255777725225255525522255225255252252225255222555523 :=
  c20 _ (by decide +kernel)
theorem pr284 : Nat.Prime 522552222525222555252525555255525522252525525777255225555252555222525252222522252255525252253 :=
  c20 _ (by decide +kernel)
theorem pr285 : Nat.Prime 2222555522225225525252555555255252555225555225775555222255552552252525222222522525222552222553 :=
  chk_prime _ [(9999999900000001, 1, 2), (99990001, 1, 2), (5882353, 1, 2), (9901, 1, 2), (137, 1, 2), (101, 1, 2), (73, 1, 2), (37, 1, 2), (17, 1, 2), (13, 1, 2), (11, 1, 2), (7, 1, 2), (3, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr193, pr154, pr143, pr98, pr26, pr21, pr19, pr11, pr6, pr5, pr4, pr3, pr1])
private def w21 : List (ℕ × ℕ × ℕ) := [(39526741, 1, 2), (4188901, 1, 2), (2906161, 1, 2), (27961, 1, 2), (9901, 1, 2), (9091, 1, 2), (3541, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (101, 1, 2)]
private lemma p21 : ∀ x ∈ w21, x.1.Prime := by
    intro w hw
    simp only [w21, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr153, pr141, pr138, pr106, pr98, pr96, pr81, pr73, pr41, pr39, pr34, pr21]
private lemma c21 (N : ℕ) (h : chk N w21 = true) : N.Prime := chk_prime _ _ h p21
theorem pr286 : Nat.Prime 25555252552225555525252252555525525777777777777777777777777752222525225552222252525525222252253 :=
  c21 _ (by decide +kernel)
theorem pr287 : Nat.Prime 222255555225525522552255222525225225777777777777777777777777555522222552252255225522555252552553 :=
  c21 _ (by decide +kernel)
theorem pr288 : Nat.Prime 5555555255522252555552252555555555555777777777777777777777772222222522255525222225525222222222223 :=
  c21 _ (by decide +kernel)
theorem pr289 : Nat.Prime 22225525225252222225522225522225552255777777777777777777777755552252552525555552255552255552225523 :=
  c21 _ (by decide +kernel)
private def w22 : List (ℕ × ℕ × ℕ) := [(39526741, 1, 2), (4188901, 1, 2), (2906161, 1, 2), (27961, 1, 2), (9901, 1, 2), (9091, 1, 2), (3541, 1, 2), (2161, 1, 2), (271, 1, 2), (241, 1, 2), (211, 1, 2), (101, 1, 2), (61, 1, 2)]
private lemma p22 : ∀ x ∈ w22, x.1.Prime := by
    intro w hw
    simp only [w22, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr153, pr141, pr138, pr106, pr98, pr96, pr81, pr73, pr41, pr39, pr34, pr21, pr17]
private lemma c22 (N : ℕ) (h : chk N w22 = true) : N.Prime := chk_prime _ _ h p22
theorem pr290 : Nat.Prime 255255255552552525255252225555522522525777777777777777777777522522522225225252522525552222255255253 :=
  c22 _ (by decide +kernel)
theorem pr291 : Nat.Prime 2525225222222222522552255255555552255555777777777777777777775252552555555555255225522522222225522223 :=
  c22 _ (by decide +kernel)
end OMA.A069837

theorem OMA.solution : OMA.R_oeis_a069837_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A069837.fin _ 2 OMA.A069837.pr0 (by decide +kernel)
  · exact OMA.A069837.fin _ 73 OMA.A069837.pr19 (by decide +kernel)
  · exact OMA.A069837.fin _ 353 OMA.A069837.pr49 (by decide +kernel)
  · exact OMA.A069837.fin _ 7253 OMA.A069837.pr93 (by decide +kernel)
  · exact OMA.A069837.fin _ 32353 OMA.A069837.pr108 (by decide +kernel)
  · exact OMA.A069837.fin _ 253733 OMA.A069837.pr123 (by decide +kernel)
  · exact OMA.A069837.fin _ 2355253 OMA.A069837.pr137 (by decide +kernel)
  · exact OMA.A069837.fin _ 23355257 OMA.A069837.pr148 (by decide +kernel)
  · exact OMA.A069837.fin _ 752373773 OMA.A069837.pr165 (by decide +kernel)
  · exact OMA.A069837.fin _ 5233233527 OMA.A069837.pr168 (by decide +kernel)
  · exact OMA.A069837.fin _ 52552772257 OMA.A069837.pr170 (by decide +kernel)
  · exact OMA.A069837.fin _ 222232373273 OMA.A069837.pr174 (by decide +kernel)
  · exact OMA.A069837.fin _ 2525357527573 OMA.A069837.pr182 (by decide +kernel)
  · exact OMA.A069837.fin _ 23557575522773 OMA.A069837.pr186 (by decide +kernel)
  · exact OMA.A069837.fin _ 575375523522557 OMA.A069837.pr188 (by decide +kernel)
  · exact OMA.A069837.fin _ 3232757723273537 OMA.A069837.pr190 (by decide +kernel)
  · exact OMA.A069837.fin _ 77533775375327753 OMA.A069837.pr196 (by decide +kernel)
  · exact OMA.A069837.fin _ 223252573532575753 OMA.A069837.pr198 (by decide +kernel)
  · exact OMA.A069837.fin _ 7322755757333355277 OMA.A069837.pr202 (by decide +kernel)
  · exact OMA.A069837.fin _ 52223727257775737353 OMA.A069837.pr205 (by decide +kernel)
  · exact OMA.A069837.fin _ 333525773522253323377 OMA.A069837.pr206 (by decide +kernel)
  · exact OMA.A069837.fin _ 2753235775775232373753 OMA.A069837.pr207 (by decide +kernel)
  · exact OMA.A069837.fin _ 33753572777753522257273 OMA.A069837.pr208 (by decide +kernel)
  · exact OMA.A069837.fin _ 352353753235552337335723 OMA.A069837.pr210 (by decide +kernel)
  · exact OMA.A069837.fin _ 5223537277732272527723353 OMA.A069837.pr213 (by decide +kernel)
  · exact OMA.A069837.fin _ 72377732733553725223253237 OMA.A069837.pr214 (by decide +kernel)
  · exact OMA.A069837.fin _ 323557272233272577553377273 OMA.A069837.pr215 (by decide +kernel)
  · exact OMA.A069837.fin _ 5323352377775523555327533233 OMA.A069837.pr216 (by decide +kernel)
  · exact OMA.A069837.fin _ 32237537572332727333372552357 OMA.A069837.pr218 (by decide +kernel)
  · exact OMA.A069837.fin _ 357577277727255732573352222757 OMA.A069837.pr219 (by decide +kernel)
  · exact OMA.A069837.fin _ 2275253527353252375357353532557 OMA.A069837.pr220 (by decide +kernel)
  · exact OMA.A069837.fin _ 23552232357777233237522337327527 OMA.A069837.pr221 (by decide +kernel)
  · exact OMA.A069837.fin _ 275353727572253252373535272527777 OMA.A069837.pr222 (by decide +kernel)
  · exact OMA.A069837.fin _ 2332572535575777237575522335337723 OMA.A069837.pr223 (by decide +kernel)
  · exact OMA.A069837.fin _ 77272253733532335333327522527257757 OMA.A069837.pr226 (by decide +kernel)
  · exact OMA.A069837.fin _ 253225322752723553322523752273355253 OMA.A069837.pr227 (by decide +kernel)
  · exact OMA.A069837.fin _ 2225555552525777777777775552222225253 OMA.A069837.pr228 (by decide +kernel)
  · exact OMA.A069837.fin _ 52225525225555777777777725552252552223 OMA.A069837.pr229 (by decide +kernel)
  · exact OMA.A069837.fin _ 252225222252225777777777525552555525553 OMA.A069837.pr230 (by decide +kernel)
  · exact OMA.A069837.fin _ 5522225552252525777777772255552225525253 OMA.A069837.pr231 (by decide +kernel)
  · exact OMA.A069837.fin _ 55252222555225525777777722525555222552253 OMA.A069837.pr232 (by decide +kernel)
  · exact OMA.A069837.fin _ 525522252222225255777777252255525555552523 OMA.A069837.pr233 (by decide +kernel)
  · exact OMA.A069837.fin _ 2525255252222225255777775252522525555552523 OMA.A069837.pr234 (by decide +kernel)
  · exact OMA.A069837.fin _ 25525552222252222525777752252225555525555253 OMA.A069837.pr235 (by decide +kernel)
  · exact OMA.A069837.fin _ 552525255552555225225777225252522225222552553 OMA.A069837.pr236 (by decide +kernel)
  · exact OMA.A069837.fin _ 2555222522255522555555775222555255522255222223 OMA.A069837.pr237 (by decide +kernel)
  · exact OMA.A069837.fin _ 55552555225555525777777777777722225222552222253 OMA.A069837.pr238 (by decide +kernel)
  · exact OMA.A069837.fin _ 522522255222552225777777777777255255522555225553 OMA.A069837.pr239 (by decide +kernel)
  · exact OMA.A069837.fin _ 2555525255255525525777777777775222252522522252253 OMA.A069837.pr240 (by decide +kernel)
  · exact OMA.A069837.fin _ 25555222252555552555777777777752222555525222225223 OMA.A069837.pr241 (by decide +kernel)
  · exact OMA.A069837.fin _ 222252525525525555555777777777555525252252252222223 OMA.A069837.pr242 (by decide +kernel)
  · exact OMA.A069837.fin _ 2252225555555522225555777777775525552222222255552223 OMA.A069837.pr243 (by decide +kernel)
  · exact OMA.A069837.fin _ 25255222552522222552525777777752522555225255555225253 OMA.A069837.pr244 (by decide +kernel)
  · exact OMA.A069837.fin _ 552225552252522552225225777777225552225525255225552553 OMA.A069837.pr245 (by decide +kernel)
  · exact OMA.A069837.fin _ 2525552222522552552522255777775252225555255225225255523 OMA.A069837.pr246 (by decide +kernel)
  · exact OMA.A069837.fin _ 55552552252252525255525525777722225225525525252522252253 OMA.A069837.pr247 (by decide +kernel)
  · exact OMA.A069837.fin _ 222222255525255552255552525777555555522252522225522225253 OMA.A069837.pr248 (by decide +kernel)
  · exact OMA.A069837.fin _ 5225255525255552555552225255772552522252522225222225552523 OMA.A069837.pr249 (by decide +kernel)
  · exact OMA.A069837.fin _ 25222222222252555225255777777777777752555555555525222552523 OMA.A069837.pr250 (by decide +kernel)
  · exact OMA.A069837.fin _ 222525525552252522225255777777777777555252252225525255552523 OMA.A069837.pr251 (by decide +kernel)
  · exact OMA.A069837.fin _ 5255525222522255555522555777777777772522252555255522222255223 OMA.A069837.pr252 (by decide +kernel)
  · exact OMA.A069837.fin _ 55525225552222522555252555777777777722252552225555255222525223 OMA.A069837.pr253 (by decide +kernel)
  · exact OMA.A069837.fin _ 525252552522222225522555225777777777252525225255555552255222553 OMA.A069837.pr254 (by decide +kernel)
  · exact OMA.A069837.fin _ 5255522225555252522525225555777777772522255552222525255252552223 OMA.A069837.pr255 (by decide +kernel)
  · exact OMA.A069837.fin _ 52225255555222522552252222255777777725552522222555255225525555523 OMA.A069837.pr256 (by decide +kernel)
  · exact OMA.A069837.fin _ 225525522522252222525525525255777777552252255255525555252252252523 OMA.A069837.pr257 (by decide +kernel)
  · exact OMA.A069837.fin _ 5222222552522222255525555225255777772555555225255555522252222552523 OMA.A069837.pr258 (by decide +kernel)
  · exact OMA.A069837.fin _ 52555255222525552525225555255555777725222522555252225252552222522223 OMA.A069837.pr259 (by decide +kernel)
  · exact OMA.A069837.fin _ 252255252525555555252522225252555777525522525252222222525255552525223 OMA.A069837.pr260 (by decide +kernel)
  · exact OMA.A069837.fin _ 5555255522222525225552222552225555772222522255555252552225555225552223 OMA.A069837.pr261 (by decide +kernel)
  · exact OMA.A069837.fin _ 52552552252522252555552252225777777777777725225225525255525222225525553 OMA.A069837.pr262 (by decide +kernel)
  · exact OMA.A069837.fin _ 222552552525552522525555555255777777777777555225225252225255252222222523 OMA.A069837.pr263 (by decide +kernel)
  · exact OMA.A069837.fin _ 2522522525555552252252555252525777777777775255255252222225525525222525253 OMA.A069837.pr264 (by decide +kernel)
  · exact OMA.A069837.fin _ 22252555255522522222522525222525777777777755525222522255255555255252555253 OMA.A069837.pr265 (by decide +kernel)
  · exact OMA.A069837.fin _ 225222525552222225255222222255525777777777552555252225555552522555555522253 OMA.A069837.pr266 (by decide +kernel)
  · exact OMA.A069837.fin _ 5255555225552522222225555522252225777777772522222552225255555552222255525553 OMA.A069837.pr267 (by decide +kernel)
  · exact OMA.A069837.fin _ 22522225222255525225255252525555255777777755255552555522252552522525252222523 OMA.A069837.pr268 (by decide +kernel)
  · exact OMA.A069837.fin _ 522552525255222552525222255522552525777777255225252522555225252555522255225253 OMA.A069837.pr269 (by decide +kernel)
  · exact OMA.A069837.fin _ 2255555555522525522555252225525255225777775522222222255252255222525552252522553 OMA.A069837.pr270 (by decide +kernel)
  · exact OMA.A069837.fin _ 52525525552555225255252255252225252525777725252252225222552522525522525552525253 OMA.A069837.pr271 (by decide +kernel)
  · exact OMA.A069837.fin _ 525255252555222522522255522252252225255777252522525222555255255522255525525552523 OMA.A069837.pr272 (by decide +kernel)
  · exact OMA.A069837.fin _ 5552252255522255555525252552225225555225772225525522255522222252525225552552222553 OMA.A069837.pr273 (by decide +kernel)
  · exact OMA.A069837.fin _ 22522522225552522255552525255525525777777777777755255255552225255522225252522252253 OMA.A069837.pr274 (by decide +kernel)
  · exact OMA.A069837.fin _ 225225555555222555522255555225255255777777777777552552222222555222255522222552522523 OMA.A069837.pr275 (by decide +kernel)
  · exact OMA.A069837.fin _ 5252522525225552552225255555255225255777777777772525255252552225225552522222522552523 OMA.A069837.pr276 (by decide +kernel)
  · exact OMA.A069837.fin _ 22255255555255225252222222525525255255777777777755522522222522552525555555252252522523 OMA.A069837.pr277 (by decide +kernel)
  · exact OMA.A069837.fin _ 222522252555555525555222222255522555555777777777555255525222222252222555555522255222223 OMA.A069837.pr278 (by decide +kernel)
  · exact OMA.A069837.fin _ 5255555255225252522552225552222525525255777777772522222522552525255225552225555252252523 OMA.A069837.pr279 (by decide +kernel)
  · exact OMA.A069837.fin _ 22255255222552522522522555522525222525255777777755522522555225255255255222255252555252523 OMA.A069837.pr280 (by decide +kernel)
  · exact OMA.A069837.fin _ 255555525255552552252225252522525225225525777777522222252522225225525552525255252552552253 OMA.A069837.pr281 (by decide +kernel)
  · exact OMA.A069837.fin _ 2255525525222525255552525525222255255252255777775522252252555252522225252252555522522525523 OMA.A069837.pr282 (by decide +kernel)
  · exact OMA.A069837.fin _ 52552522252255522552522525525552522555222255777725225255525522255225255252252225255222555523 OMA.A069837.pr283 (by decide +kernel)
  · exact OMA.A069837.fin _ 522552222525222555252525555255525522252525525777255225555252555222525252222522252255525252253 OMA.A069837.pr284 (by decide +kernel)
  · exact OMA.A069837.fin _ 2222555522225225525252555555255252555225555225775555222255552552252525222222522525222552222553 OMA.A069837.pr285 (by decide +kernel)
  · exact OMA.A069837.fin _ 25555252552225555525252252555525525777777777777777777777777752222525225552222252525525222252253 OMA.A069837.pr286 (by decide +kernel)
  · exact OMA.A069837.fin _ 222255555225525522552255222525225225777777777777777777777777555522222552252255225522555252552553 OMA.A069837.pr287 (by decide +kernel)
  · exact OMA.A069837.fin _ 5555555255522252555552252555555555555777777777777777777777772222222522255525222225525222222222223 OMA.A069837.pr288 (by decide +kernel)
  · exact OMA.A069837.fin _ 22225525225252222225522225522225552255777777777777777777777755552252552525555552255552255552225523 OMA.A069837.pr289 (by decide +kernel)
  · exact OMA.A069837.fin _ 255255255552552525255252225555522522525777777777777777777777522522522225225252522525552222255255253 OMA.A069837.pr290 (by decide +kernel)
  · exact OMA.A069837.fin _ 2525225222222222522552255255555552255555777777777777777777775252552555555555255225522522222225522223 OMA.A069837.pr291 (by decide +kernel)
