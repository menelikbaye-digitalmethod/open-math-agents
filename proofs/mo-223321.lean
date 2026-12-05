import OMAStatements.S_mo_223321
import Mathlib

open Filter
open scoped Topology

namespace MO223321Aux

/-- The recursively defined table on `1..M` (second argument read modulo `M`, `0` meaning `M`). -/
def T (M : ℕ) : ℕ → ℕ → ℕ
  | p, 0 => if p < M then M else (M - 1) % M + 1
  | p, q + 1 =>
    if hM : p < M then
      (if h : p < T M p q then T M (T M p q) (p + 1) else 0)
    else (q + 1 + M - 1) % M + 1
termination_by p q => (M - p, q)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)
    | exact Prod.Lex.left _ _ (by omega)

lemma T_zero (M p : ℕ) (hp : p < M) : T M p 0 = M := by
  rw [T.eq_1]; simp [hp]

lemma T_top (M p q : ℕ) (hp : M ≤ p) : T M p q = (q + M - 1) % M + 1 := by
  cases q with
  | zero => rw [T.eq_1]; simp [show ¬ p < M by omega]
  | succ q => rw [T.eq_2]; simp [show ¬ p < M by omega]

lemma T_succ (M p q : ℕ) (hp : p < M) (h : p < T M p q) :
    T M p (q + 1) = T M (T M p q) (p + 1) := by
  rw [T.eq_2]; simp [hp, h]

lemma T_range (M : ℕ) : ∀ k p, M - p = k → p < M → ∀ q, p < T M p q ∧ T M p q ≤ M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hp q
    induction q with
    | zero => rw [T_zero M p hp]; omega
    | succ q ihq =>
      rw [T_succ M p q hp ihq.1]
      by_cases hx : T M p q < M
      · have := ih (M - T M p q) (by omega) (T M p q) rfl hx (p + 1)
        omega
      · rw [T_top M _ _ (by omega)]
        have : (p + 1 + M - 1) % M = p := by
          rw [show p + 1 + M - 1 = p + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        omega

lemma T_gt (M p q : ℕ) (hp : p < M) : p < T M p q := (T_range M _ p rfl hp q).1
lemma T_le (M p q : ℕ) (hp : p < M) : T M p q ≤ M := (T_range M _ p rfl hp q).2

lemma T_pos (M p q : ℕ) (hM : 0 < M) : 1 ≤ T M p q := by
  by_cases hp : p < M
  · have := T_gt M p q hp; omega
  · rw [T_top M p q (by omega)]; omega

lemma T_le' (M p q : ℕ) (hM : 0 < M) : T M p q ≤ M := by
  by_cases hp : p < M
  · exact T_le M p q hp
  · rw [T_top M p q (by omega)]; have := Nat.mod_lt (q + M - 1) hM; omega

lemma T_rec (M p q : ℕ) (hp : p < M) : T M p (q + 1) = T M (T M p q) (p + 1) :=
  T_succ M p q hp (T_gt M p q hp)

/-- Once a row reaches `M` it starts over. -/
lemma T_hit (M p a : ℕ) (hp : p < M) (ha : T M p a = M) : ∀ r, T M p (a + r) = T M p r := by
  intro r
  induction r with
  | zero => rw [Nat.add_zero, ha, T_zero M p hp]
  | succ r ih => rw [← Nat.add_assoc, T_rec M p _ hp, ih, ← T_rec M p _ hp]

/-- A function that starts at `top` and starts over whenever it hits `top` hits it exactly at the
multiples of some `t ≥ 1`. -/
lemma hit_set (F : ℕ → ℕ) (top : ℕ) (h0 : F 0 = top)
    (hh : ∀ a, F a = top → ∀ r, F (a + r) = F r) (hex : ∃ a, 0 < a ∧ F a = top) :
    ∃ t, 0 < t ∧ ∀ q, F q = top ↔ t ∣ q := by
  classical
  let t := Nat.find hex
  have ht : 0 < t ∧ F t = top := Nat.find_spec hex
  have hmin : ∀ s, s < t → ¬ (0 < s ∧ F s = top) := fun s hs => Nat.find_min hex hs
  have hmul : ∀ k r, F (t * k + r) = F r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [show t * (k + 1) + r = t + (t * k + r) by ring, hh t ht.2, ih]
  refine ⟨t, ht.1, fun q => ⟨fun hq => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · have e := hmul (q / t) (q % t)
    rw [Nat.div_add_mod] at e
    by_contra hd
    have : q % t ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    exact hmin (q % t) (Nat.mod_lt _ ht.1) ⟨Nat.pos_of_ne_zero this, e ▸ hq⟩
  · rw [hk, ← Nat.add_zero (t * k), hmul, h0]

lemma T_zero' (M p : ℕ) (hM : 0 < M) : T M p 0 = M := by
  by_cases hp : p < M
  · exact T_zero M p hp
  · rw [T_top M p 0 (by omega)]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

lemma modfix (x M d : ℕ) (hM : 0 < M) (hd : d ∣ M) :
    ((x + M - 1) % M + 1) % d = (x + M) % d := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod, show x + M - 1 + 1 = x + M by omega]

lemma top_id (M x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ M) : (x + M - 1) % M + 1 = x := by
  rw [show x + M - 1 = (x - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The Laver property: every row ends with `M`. -/
def Lv (M : ℕ) : Prop := ∀ p, 1 ≤ p → p ≤ M → T M p M = M

lemma T_period (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q : ℕ) :
    T M p (q + M) = T M p q := by
  by_cases hp : p < M
  · rw [Nat.add_comm]; exact T_hit M p M hp (hL p hp1 hpM) q
  · rw [T_top M p _ (by omega), T_top M p _ (by omega),
      show q + M + M - 1 = (q + M - 1) + M by omega, Nat.add_mod_right]

lemma T_mod (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q : ℕ) :
    T M p (q % M) = T M p q := by
  conv_rhs => rw [← Nat.mod_add_div q M]
  generalize q / M = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, T_period M hM hL p hp1 hpM, ih]

lemma T_cong (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q q' : ℕ)
    (h : q % M = q' % M) : T M p q = T M p q' := by
  rw [← T_mod M hM hL p hp1 hpM q, h, T_mod M hM hL p hp1 hpM q']

lemma T_in (M p q : ℕ) (hM : 0 < M) : 1 ≤ T M p q ∧ T M p q ≤ M := ⟨T_pos M p q hM, T_le' M p q hM⟩

theorem LD (M : ℕ) (hM : 0 < M) (hL : Lv M) : ∀ k a, M - a = k → 1 ≤ a → a ≤ M →
    ∀ j b, M - b = j → 1 ≤ b → b ≤ M → ∀ c, T M a (T M b c) = T M (T M a b) (T M a c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro a hk ha1 haM j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro b hj hb1 hbM c
  by_cases hA : a < M
  · by_cases hB : b < M
    · induction c with
      | zero =>
        rw [T_zero M b hB, hL a ha1 haM, T_zero M a hA]
        have := T_in M a b hM
        rw [hL _ this.1 this.2]
      | succ c ihc =>
        have hbc := T_gt M b c hB
        have hbc' := T_le M b c hB
        have hab := T_gt M a b hA
        have hab' := T_le M a b hA
        have hac := T_in M a c hM
        rw [T_rec M b c hB]
        rw [ihj (M - T M b c) (by omega) (T M b c) rfl (by omega) hbc' (b + 1)]
        rw [ihc, T_rec M a b hA]
        rw [← ihk (M - T M a b) (by omega) (T M a b) rfl (by omega) hab' _ (T M a c) rfl hac.1
          hac.2 (a + 1)]
        rw [← T_rec M a c hA]
    · have hb : b = M := by omega
      have hac := T_in M a c hM
      rw [hb, hL a ha1 haM, T_top M M (T M a c) le_rfl, top_id M _ hac.1 hac.2, T_top M M c le_rfl]
      apply T_cong M hM hL a ha1 haM
      rw [modfix c M M hM dvd_rfl, Nat.add_mod_right]
  · have ha : a = M := by omega
    have hbc := T_in M b c hM
    rw [ha, T_top M M _ le_rfl, top_id M _ hbc.1 hbc.2, T_top M M b le_rfl, top_id M b hb1 hbM]
    apply T_cong M hM hL b hb1 hbM
    rw [T_top M M c le_rfl, modfix c M M hM dvd_rfl, Nat.add_mod_right]

def pi (N p : ℕ) : ℕ := (p + N - 1) % N + 1

lemma pi_in (N p : ℕ) (hN : 0 < N) : 1 ≤ pi N p ∧ pi N p ≤ N := by
  unfold pi; have := Nat.mod_lt (p + N - 1) hN; omega

lemma pi_mod (N p : ℕ) (hN : 0 < N) : pi N p % N = p % N := by
  unfold pi; rw [modfix p N N hN dvd_rfl, Nat.add_mod_right]

lemma pi_eq (N x y : ℕ) (hN : 0 < N) (h1 : 1 ≤ y) (h2 : y ≤ N) (h : x % N = y % N) :
    pi N x = y := by
  unfold pi
  rw [show x + N - 1 = x + (N - 1) by omega, Nat.add_mod, h, ← Nat.add_mod,
    show y + (N - 1) = y + N - 1 by omega, top_id N y h1 h2]

lemma T_one (N y : ℕ) (hN : 0 < N) (h1 : 1 ≤ y) (h2 : y ≤ N) : T N y 1 % N = (y + 1) % N := by
  by_cases hy : y < N
  · rw [T_rec N y 0 hy, T_zero N y hy, T_top N N _ le_rfl, top_id N (y + 1) (by omega) (by omega)]
  · have : y = N := by omega
    subst this
    rw [T_top y y 1 le_rfl, show 1 + y - 1 = 0 + y by omega, Nat.add_mod_right, Nat.zero_mod,
      Nat.zero_add, Nat.add_comm y 1, Nat.add_mod_right]

theorem hom (N : ℕ) (hN : 0 < N) (hL : Lv N) : ∀ k p, 2 * N - p = k → 1 ≤ p → p ≤ 2 * N →
    ∀ q, T (2 * N) p q % N = T N (pi N p) q % N := by
  have hd : N ∣ 2 * N := Dvd.intro_left 2 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro p hk hp1 hp2 q
  have hpi := pi_in N p hN
  by_cases hp : p < 2 * N
  · induction q with
    | zero => rw [T_zero' _ _ (by omega), T_zero' _ _ hN, Nat.mul_mod_left, Nat.mod_self]
    | succ q ihq =>
      have hx := T_gt (2 * N) p q hp
      have hx' := T_le (2 * N) p q hp
      rw [T_rec _ _ _ hp, ihk _ (by omega) (T (2 * N) p q) rfl (by omega) hx' (p + 1)]
      have hy := T_in N (pi N p) q hN
      rw [pi_eq N _ _ hN hy.1 hy.2 ihq]
      by_cases hq : pi N p < N
      · rw [T_rec N _ q hq]
        congr 1
        apply T_cong N hN hL _ hy.1 hy.2
        rw [Nat.add_mod p, ← pi_mod N p hN, ← Nat.add_mod]
      · have hpN : pi N p = N := by omega
        have hp0 : p % N = 0 := by rw [← pi_mod N p hN, hpN, Nat.mod_self]
        rw [T_cong N hN hL _ hy.1 hy.2 (p + 1) 1 (by rw [Nat.add_mod, hp0, Nat.zero_add, Nat.mod_mod]),
          T_one N _ hN hy.1 hy.2, hpN, T_top N N q le_rfl, T_top N N (q + 1) le_rfl,
          Nat.add_mod ((q + N - 1) % N + 1) 1 N, modfix q N N hN dvd_rfl, ← Nat.add_mod,
          modfix (q + 1) N N hN dvd_rfl]
        ring_nf
  · have hp' : p = 2 * N := by omega
    rw [hp', T_top _ _ _ le_rfl, modfix q (2 * N) N (by omega) hd]
    have : pi N (2 * N) = N := pi_eq N _ _ hN (by omega) le_rfl (by rw [Nat.mul_mod_left, Nat.mod_self])
    rw [this, T_top N N q le_rfl, modfix q N N hN dvd_rfl, Nat.add_mod_right, Nat.add_mod,
      Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

lemma two_cases (N x : ℕ) (hN : 0 < N) (h1 : 1 ≤ x) (h2 : x ≤ 2 * N) (h : x % N = 0) :
    x = N ∨ x = 2 * N := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp at h1
    · exact hc
  have hc2 : c ≤ 2 := by
    by_contra hc
    nlinarith
  interval_cases c <;> simp [Nat.mul_comm]

lemma exists_hit (M p : ℕ) (hp : p < M) : ∃ a, 0 < a ∧ T M p a = M := by
  have claim : ∀ q, (∃ a, 0 < a ∧ T M p a = M) ∨ p + q ≤ T M p q := by
    intro q
    induction q with
    | zero => right; rw [T_zero M p hp]; omega
    | succ q ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hq : T M p q < M
        · right
          rw [T_rec M p q hp]
          have := T_gt M (T M p q) (p + 1) hq
          omega
        · by_cases hq0 : q = 0
          · subst hq0
            right
            rw [T_rec M p 0 hp, T_zero M p hp, T_top M M _ le_rfl,
              top_id M (p + 1) (by omega) (by omega)]
          · left
            exact ⟨q, by omega, by have := T_le M p q hp; omega⟩
  rcases claim (M + 1) with h | h
  · exact h
  · have := T_le M p (M + 1) hp
    omega

theorem laver_all : ∀ n, Lv (2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro p h1 h2
    have : p = 1 := by simp at h2; omega
    subst this
    simp [T_top]
  | succ n ih =>
    set N := 2 ^ n with hNdef
    have hN : 0 < N := by positivity
    rw [pow_succ, Nat.mul_comm]
    intro p h1 h2
    by_cases hp : p < 2 * N
    · have hhom := hom N hN ih _ p rfl h1 h2
      have hpi := pi_in N p hN
      have f1 : T (2 * N) p N % N = 0 := by
        rw [hhom, ih _ hpi.1 hpi.2, Nat.mod_self]
      have f2 : T (2 * N) p (2 * N) % N = 0 := by
        rw [hhom, two_mul, T_period N hN ih _ hpi.1 hpi.2, ih _ hpi.1 hpi.2, Nat.mod_self]
      have r1 := T_in (2 * N) p N (by omega)
      have r2 := T_in (2 * N) p (2 * N) (by omega)
      have v1 := two_cases N _ hN r1.1 r1.2 f1
      have v2 := two_cases N _ hN r2.1 r2.2 f2
      rcases v2 with h | h
      · exfalso
        rcases v1 with h1' | h1'
        · have det : ∀ r, T (2 * N) p (N + r) = T (2 * N) p (2 * N + r) := by
            intro r
            induction r with
            | zero => rw [Nat.add_zero, Nat.add_zero, h1', h]
            | succ r ihr => rw [← Nat.add_assoc, ← Nat.add_assoc, T_rec _ _ _ hp, T_rec _ _ _ hp, ihr]
          have per : ∀ k, T (2 * N) p (N + k * N) = N := by
            intro k
            induction k with
            | zero => rw [Nat.zero_mul, Nat.add_zero, h1']
            | succ k ihk =>
              rw [show N + (k + 1) * N = 2 * N + k * N by ring, ← det, ihk]
          obtain ⟨a, ha0, ha⟩ := exists_hit (2 * N) p hp
          have mul : ∀ k, T (2 * N) p (a * k) = 2 * N := by
            intro k
            induction k with
            | zero => rw [Nat.mul_zero, T_zero _ _ hp]
            | succ k ihk => rw [Nat.mul_succ, Nat.add_comm, T_hit _ _ _ hp ha, ihk]
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          have := mul N
          rw [show (a' + 1) * N = N + a' * N by ring, per] at this
          omega
        · have := T_hit _ _ N hp h1' N
          rw [← two_mul, h1'] at this
          omega
      · exact h
    · have : p = 2 * N := by omega
      subst this
      rw [T_top _ _ _ le_rfl, top_id _ _ (by omega) le_rfl]

open OMA.S_mo_223321

noncomputable def lop (n : ℕ) (x y : Entry n) : Entry n :=
  ((T (2 ^ n) (pi (2 ^ n) x.val) y.val : ℕ) : ZMod (2 ^ n))

lemma castpi (n : ℕ) (x : ZMod (2 ^ n)) : ((pi (2 ^ n) x.val : ℕ) : ZMod (2 ^ n)) = x := by
  have hM : 0 < 2 ^ n := by positivity
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_natCast_iff', pi_mod _ _ hM]
  simp

lemma rep_cast (n w : ℕ) (h1 : 1 ≤ w) (h2 : w ≤ 2 ^ n) :
    pi (2 ^ n) ((w : ZMod (2 ^ n)).val) = w := by
  have hM : 0 < 2 ^ n := by positivity
  rw [ZMod.val_natCast]
  exact pi_eq _ _ _ hM h1 h2 (Nat.mod_mod _ _)

lemma lop_laver (n : ℕ) : IsLaverTable (lop n) := by
  have hM : 0 < 2 ^ n := by positivity
  have hL := laver_all n
  constructor
  · intro x
    have hr := pi_in (2 ^ n) x.val hM
    unfold lop
    rw [T_cong _ hM hL _ hr.1 hr.2 _ 1 (by rw [ZMod.val_one_eq_one_mod, Nat.mod_mod])]
    have : ((T (2 ^ n) (pi (2 ^ n) x.val) 1 : ℕ) : ZMod (2 ^ n)) =
        ((pi (2 ^ n) x.val + 1 : ℕ) : ZMod (2 ^ n)) := by
      rw [ZMod.natCast_eq_natCast_iff', T_one _ _ hM hr.1 hr.2]
    rw [this, Nat.cast_add, castpi, Nat.cast_one]
  · intro x y z
    have hx := pi_in (2 ^ n) x.val hM
    have hy := pi_in (2 ^ n) y.val hM
    have hxy := T_in (2 ^ n) (pi (2 ^ n) x.val) y.val hM
    unfold lop
    rw [rep_cast n _ hxy.1 hxy.2, ZMod.val_natCast, ZMod.val_natCast,
      T_mod _ hM hL _ hx.1 hx.2, T_mod _ hM hL _ hxy.1 hxy.2,
      LD _ hM hL _ _ rfl hx.1 hx.2 _ _ rfl hy.1 hy.2 z.val]
    congr 2
    apply T_cong _ hM hL _ hx.1 hx.2
    rw [pi_mod _ _ hM]

lemma dist_lower (n : ℕ) (hn : 1 ≤ n) (op : Entry n → Entry n → Entry n) (hop : IsLaverTable op) :
    (1 : ℝ) / 4 ≤ Metric.hausdorffDist (tablePoints op) gasketWithTopEdge := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hval1 : (1 : ZMod (2 ^ n)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hne : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at hval1; exact absurd hval1 (by norm_num)
  have hop01 : op 0 1 = 1 := by rw [hop.1]; simp
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have c0 : coordinate (0 : Entry n) = 1 := by
    simp only [coordinate, if_true]; field_simp
  have c1 : coordinate (1 : Entry n) = 1 / 2 ^ n := by
    simp only [coordinate, if_neg hne, hval1, Nat.cast_one]
  have hε : (1 : ℝ) / 2 ^ n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast h2n
    linarith
  have hε0 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  set P : Plane := (coordinate (0 : Entry n), coordinate (op 0 1)) with hPdef
  have hP : P ∈ tablePoints op := ⟨((0 : Entry n), (1 : Entry n)), rfl⟩
  have hPe : P = (1, 1 / 2 ^ n) := by rw [hPdef, hop01, c0, c1]
  have sub : gasketWithTopEdge ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1) := by
    intro z hz
    rcases hz with hz | hz
    · have h0 : 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1 := Set.mem_iInter.mp hz 0
      exact ⟨⟨h0.1, by linarith⟩, ⟨by linarith, h0.2.2⟩⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      simp only [Set.mem_singleton_iff] at h3
      exact ⟨⟨h1, by rw [h3]; norm_num⟩, ⟨h2, by rw [h3]⟩⟩
  have gne : gasketWithTopEdge.Nonempty := ⟨((0 : ℝ), (1 : ℝ)), Or.inr ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨P, hP⟩ gne
    (Set.finite_range _).isBounded ((Metric.isBounded_Icc _ _).subset sub)
  refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hP fin)
  rw [Metric.le_infDist gne]
  intro z hz
  rw [hPe, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases hz with hz | hz
  · have h0 : 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1 := Set.mem_iInter.mp hz 0
    by_cases hc : z.1 ≤ 3 / 4
    · apply le_max_of_le_left
      rw [abs_of_nonneg (by linarith)]; linarith
    · apply le_max_of_le_right
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨_, h3⟩ := hz
    simp only [Set.mem_singleton_iff] at h3
    apply le_max_of_le_right
    rw [h3, abs_of_nonpos (by linarith)]; linarith

end MO223321Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223321.main) := by
  intro h
  have ht := h (fun n => MO223321Aux.lop n) (fun n => MO223321Aux.lop_laver n)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨n, hn, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  exact absurd hn (not_lt.mpr (MO223321Aux.dist_lower n hn1 _ (MO223321Aux.lop_laver n)))
