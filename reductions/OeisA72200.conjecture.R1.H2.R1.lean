import OMAReductions.R_OeisA72200_conjecture_R1

/-!
# Decimal windows and isolated factorials with exactly 24 sixes

The leading-prefix theorem is elementary and unconditional. Near a large power of ten
we divide each successive factorial by another power of ten. The resulting sequence
crosses a chosen prefix interval in steps small enough to stay there for a whole run.
This makes it sufficient to rule out a counterexample followed by 25 ordinary products
without exactly 24 sixes. A kernel certificate rules out indices up to 20000 in the
assigned tail. For the remaining finite step, the file proves the zero-stripped
suffix formula and the recurrence modulo a power of five.
-/

namespace OMA.R_OeisA72200_conjecture_R1_H2_R1

lemma block_lower (n j : ℕ) : n.factorial * n ^ j ≤ (n + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ n j, Nat.factorial_succ, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n + j + 1)]
    exact Nat.mul_le_mul ih (by omega)

lemma block_upper (n j u : ℕ) (h : n + j ≤ u) : (n + j).factorial ≤ n.factorial * u ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ n j, Nat.factorial_succ, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n + j + 1)]
    exact Nat.mul_le_mul (ih (by omega)) h

lemma lower_ratio (d j : ℕ) : (d + j) * d ^ j ≤ d * (d + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    calc
      (d + (j + 1)) * (d ^ j * d) ≤ ((d + j) * d ^ j) * (d + 1) := by nlinarith only [Nat.zero_le (j * d ^ j)]
      _ ≤ (d * (d + 1) ^ j) * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma upper_ratio (a d j : ℕ) (h : 2 * (a + j) ≤ d) : a * (d + 2) ^ j ≤ (a + j) * d ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    calc
      a * (d + 2) ^ j * (d + 2) ≤ ((a + j) * d ^ j) * (d + 2) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ((a + j) * (d + 2)) * d ^ j := by ring
      _ ≤ ((a + (j + 1)) * d) * d ^ j := Nat.mul_le_mul_right _ (by nlinarith only [h])
      _ = _ := by ring

lemma small_overshoot (p d l j : ℕ) (hd : 2 * ((p + 1) * (l + 1)) ≤ d) (hj : j ≤ l + 1) :
    p * (d + 2) ^ j ≤ (p + 1) * d ^ j := by
  have hstep : p * (l + 1) + j ≤ (p + 1) * (l + 1) := by nlinarith only [hj]
  have h := upper_ratio (p * (l + 1)) d j (by omega)
  apply Nat.le_of_mul_le_mul_left (c := l + 1) _ (by omega)
  calc
    (l + 1) * (p * (d + 2) ^ j) = (p * (l + 1)) * (d + 2) ^ j := by ring
    _ ≤ (p * (l + 1) + j) * d ^ j := h
    _ ≤ ((p + 1) * (l + 1)) * d ^ j := Nat.mul_le_mul_right _ hstep
    _ = _ := by ring

/-- In a whole band of starting indices, a fixed number of steps suffices to encounter a run with the chosen prefix. -/
lemma prefix_window (p l e k n : ℕ) (hp : 0 < p)
    (he : 2 * ((p + 1) * (l + 1)) ≤ 10 ^ e)
    (hlo : (10 ^ e + 1) * 10 ^ k ≤ n)
    (hhi : n + 10 * p * 10 ^ e + l ≤ (10 ^ e + 2) * 10 ^ k) :
    ∃ r ≤ 10 * p * 10 ^ e, ∀ i ≤ l, ∃ t : ℕ,
      p * 10 ^ t ≤ (n + r + i).factorial ∧ (n + r + i).factorial < (p + 1) * 10 ^ t := by
  let d := 10 ^ e
  let j := (10 * p) * d
  let w := 10 ^ k
  let s := d * w
  let h := Nat.log 10 n.factorial + 1
  let u := 10 ^ h
  have hd : 0 < d := by dsimp [d]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hs : 0 < s := Nat.mul_pos hd hw
  have hu : 0 < u := by dsimp [u]; positivity
  have hn : (d + 1) * w ≤ n := hlo
  have hsn : s ≤ n := by dsimp [s]; nlinarith only [hn, Nat.zero_le w]
  have huo : n.factorial < u := Nat.lt_pow_succ_log_self (by decide : 1 < 10) _
  have hul : u ≤ 10 * n.factorial := by
    dsimp [u,h]; rw [pow_succ']; exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self _ (Nat.factorial_ne_zero _))
  have hsmall : n.factorial < p * u := huo.trans_le (by simpa using Nat.mul_le_mul_right u hp)
  have hjratio : (10 * p) * d ^ j ≤ (d + 1) ^ j := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    calc
      d * (10 * p * d ^ j) = j * d ^ j := by dsimp [j]; ring
      _ ≤ (d + j) * d ^ j := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d * (d + 1) ^ j := lower_ratio d j
  have reach : p * u * s ^ j ≤ (n + j).factorial := by
    calc
      p * u * s ^ j ≤ p * (10 * n.factorial) * s ^ j := by gcongr
      _ = n.factorial * (((10 * p) * d ^ j) * w ^ j) := by dsimp [s]; rw [mul_pow]; ring
      _ ≤ n.factorial * ((d + 1) ^ j * w ^ j) := by gcongr
      _ ≤ n.factorial * n ^ j := by rw [← mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ ≤ _ := block_lower n j
  have hex : ∃ z : ℕ, p * u * s ^ z ≤ (n + z).factorial := ⟨j,reach⟩
  let r := Nat.find hex
  have hr : p * u * s ^ r ≤ (n + r).factorial := Nat.find_spec hex
  have hrj : r ≤ j := Nat.find_min' hex reach
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; simp at hr; omega
  let a := r - 1
  have har : a + 1 = r := by dsimp [a]; omega
  have hprev : (n + a).factorial < p * u * s ^ a := by
    apply Nat.lt_of_not_ge
    exact Nat.find_min hex (show a < r by omega)
  refine ⟨r, hrj, ?_⟩
  intro i hi
  let v := i + 1
  have hav : a + v = r + i := by dsimp [v]; omega
  have hmax : n + a + v ≤ (d + 2) * w := by
    change n + j + l ≤ (d + 2) * w at hhi
    omega
  have upper : (n + r + i).factorial < (p + 1) * u * s ^ (r + i) := by
    calc
      (n + r + i).factorial = (n + a + v).factorial := by congr 1; omega
      _ ≤ (n + a).factorial * ((d + 2) * w) ^ v := block_upper _ _ _ hmax
      _ < (p * u * s ^ a) * ((d + 2) * w) ^ v := Nat.mul_lt_mul_of_pos_right hprev (by positivity)
      _ = (p * (d + 2) ^ v) * (u * s ^ a * w ^ v) := by rw [mul_pow (d + 2) w v]; ring
      _ ≤ ((p + 1) * d ^ v) * (u * s ^ a * w ^ v) := Nat.mul_le_mul_right _ (small_overshoot p d l v he (by dsimp [v]; omega))
      _ = (p + 1) * u * s ^ (r + i) := by rw [← hav, pow_add s a v]; change _ = (p + 1) * u * (s ^ a * (d * w) ^ v); rw [mul_pow d w v]; ring
  have lower : p * u * s ^ (r + i) ≤ (n + r + i).factorial := by
    rw [pow_add, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul hr (Nat.pow_le_pow_left (show s ≤ n + r by omega) i)).trans (block_lower (n + r) i)
  have decimal : u * s ^ (r + i) = 10 ^ (h + (e + k) * (r + i)) := by
    change 10 ^ h * (10 ^ e * 10 ^ k) ^ (r + i) = _
    rw [pow_add 10 h, pow_mul 10 (e + k), pow_add 10 e k]
  refine ⟨h + (e + k) * (r + i), ?_, ?_⟩
  · rwa [← decimal, ← Nat.mul_assoc]
  · rwa [← decimal, ← Nat.mul_assoc]


/-- Arbitrarily far out, a prescribed positive decimal prefix occurs on every factorial in a run of any prescribed length. -/
theorem prefix_runs (p l b : ℕ) (hp : 0 < p) :
    ∃ m > b, ∀ i ≤ l, ∃ t : ℕ,
      p * 10 ^ t ≤ (m + i).factorial ∧ (m + i).factorial < (p + 1) * 10 ^ t := by
  let e := 2 * ((p + 1) * (l + 1))
  let d := 10 ^ e
  let j := 10 * p * d
  let k := b + j + l + 1
  let w := 10 ^ k
  have he : e ≤ d := (Nat.lt_pow_self (by decide : 1 < 10) (n := e)).le
  have hk : k ≤ w := (Nat.lt_pow_self (by decide : 1 < 10) (n := k)).le
  have hroom : j + l ≤ w := by dsimp [k] at hk; omega
  have hhi : (d + 1) * w + j + l ≤ (d + 2) * w := by nlinarith only [hroom]
  obtain ⟨r, _, hr⟩ := prefix_window p l e k ((d + 1) * w) hp he le_rfl hhi
  refine ⟨(d + 1) * w + r, ?_, hr⟩
  have hbw : b < w := by dsimp [k] at hk; omega
  nlinarith only [hbw, Nat.zero_le (d * w), Nat.zero_le r]

lemma digit_step (x : ℕ) :
    (Nat.digits 10 x).count 6 = (if x % 10 = 6 then 1 else 0) + (Nat.digits 10 (x / 10)).count 6 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.count_cons]; simp [Nat.add_comm]

lemma digit_split (w : ℕ) : ∀ x : ℕ, (Nat.digits 10 x).count 6 =
    (Nat.digits 10 (x % 10 ^ w)).count 6 + (Nat.digits 10 (x / 10 ^ w)).count 6 := by
  induction w with
  | zero => intro x; simp [Nat.mod_one]
  | succ w ih =>
    intro x
    have hmod : x % 10 ^ (w + 1) = x % 10 + 10 * (x / 10 % 10 ^ w) := by
      rw [pow_succ']; exact Nat.mod_mul
    have hm : (x % 10 ^ (w + 1)) % 10 = x % 10 := by rw [hmod]; omega
    have hd : (x % 10 ^ (w + 1)) / 10 = x / 10 % 10 ^ w := by rw [hmod]; omega
    have hq : x / 10 ^ (w + 1) = (x / 10) / 10 ^ w := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hx := digit_step x
    have hr := digit_step (x % 10 ^ (w + 1))
    rw [hm, hd] at hr
    rw [hq]
    have := ih (x / 10)
    omega

lemma digit_unshift (x z : ℕ) : (Nat.digits 10 (x * 10 ^ z)).count 6 = (Nat.digits 10 x).count 6 := by
  rw [digit_split z, Nat.mul_mod_left, Nat.mul_div_cancel _ (by positivity : 0 < 10 ^ z)]
  simp

lemma rich_prefix (c : ℕ) : ∃ p > 0, c ≤ (Nat.digits 10 p).count 6 := by
  let ds := List.replicate (c+1) (6 : ℕ)
  let p := Nat.ofDigits 10 ds
  have he : Nat.digits 10 p = ds := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx; have h : x = 6 := by simpa [ds] using hx
      omega
    · intro hx; simp [ds]
  have hc : (Nat.digits 10 p).count 6 = c + 1 := by rw [he]; simp [ds]
  have hp : p ≠ 0 := by intro h; simp [h] at hc
  exact ⟨p,Nat.pos_of_ne_zero hp,by omega⟩

/-- Runs with arbitrarily many sixes and arbitrarily many consecutive indices occur beyond any bound. -/
theorem rich_runs (c l b : ℕ) : ∃ m > b, ∀ i ≤ l, c ≤ (Nat.digits 10 (m + i).factorial).count 6 := by
  obtain ⟨p, hp, hc⟩ := rich_prefix c
  obtain ⟨m, hm, h⟩ := prefix_runs p l b hp
  refine ⟨m, hm, ?_⟩
  intro i hi
  obtain ⟨t, h1, h2⟩ := h i hi
  have hz := digit_split t (m + i).factorial
  rw [Nat.div_eq_of_lt_le h1 h2] at hz
  omega

lemma last_before_run (bad : ℕ → Prop) (l k m : ℕ) (hk : bad k) (hkm : k < m)
    (hrun : ∀ i ≤ l, ¬ bad (m + i)) :
    ∃ x ≥ k, bad x ∧ ∀ i, 0 < i → i ≤ l → ¬ bad (x + i) := by
  classical
  let candidates := (Finset.Ico k m).filter bad
  have mem : k ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hkm⟩,hk⟩
  let x := candidates.max' ⟨k,mem⟩
  have hx : x ∈ candidates := Finset.max'_mem _ _
  obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxk, hxm⟩ := Finset.mem_Ico.mp hi
  refine ⟨x,hxk,hb,?_⟩
  intro i hi hl hbad
  by_cases small : x + i < m
  · have hmem : x + i ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,small⟩,hbad⟩
    have bound : x + i ≤ x := Finset.le_max' _ _ hmem
    omega
  · have hdec : m + (x + i - m) = x + i := by omega
    exact hrun (x + i - m) (by omega) (hdec.symm ▸ hbad)


/-- Stripping trailing zeros after truncation retains the available low digits of the stripped value. -/
lemma strip_truncate (y w : ℕ) : (y % 10 ^ w).divMaxPow 10 =
    y.divMaxPow 10 % 10 ^ (w - padicValNat 10 y) := by
  by_cases zero : y = 0
  · simp [zero]
  let z := padicValNat 10 y
  let v := y.divMaxPow 10
  have hy : 10 ^ z * v = y := Nat.pow_padicValNat_mul_divMaxPow _ _
  by_cases small : w ≤ z
  · have hyw : 10 ^ w ∣ y := (pow_dvd_pow 10 small).trans pow_padicValNat_dvd
    have heq : w - padicValNat 10 y = 0 := Nat.sub_eq_zero_of_le small
    rw [Nat.mod_eq_zero_of_dvd hyw,heq]; simp [Nat.mod_one]
  · let g := w - z
    have hgw : z + g = w := by dsimp [g]; omega
    have hgp : 0 < g := by dsimp [g]; omega
    have hn : ¬ 10 ∣ v := Nat.not_dvd_divMaxPow (by decide : 1 < 10) zero
    have hdp : 10 ∣ 10 ^ g := dvd_pow_self _ (by omega)
    have hn' : ¬ 10 ∣ v % 10 ^ g := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd v hdp]; exact Nat.dvd_iff_mod_eq_zero.not.mp hn
    have hlo : y % 10 ^ w = 10 ^ z * (v % 10 ^ g) := by
      calc
        y % 10 ^ w = (10 ^ z * v) % (10 ^ z * 10 ^ g) := by rw [← pow_add, hgw, hy]
        _ = _ := Nat.mul_mod_mul_left _ _ _
    rw [hlo, Nat.divMaxPow_base_pow_mul (by decide : 10 ≠ 0)]
    change (v % 10 ^ g).divMaxPow 10 = v % 10 ^ g
    simp [Nat.divMaxPow,Nat.maxPowDvdDiv_of_not_dvd hn']

lemma swap_windows (x a b : ℕ) : x % 10 ^ a % 10 ^ b = x % 10 ^ b % 10 ^ a := by
  wlog h : a ≤ b generalizing a b
  · exact (this b a (by omega)).symm
  rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity : 0 < 10 ^ a)).trans_le (Nat.pow_le_pow_right (by decide) h)),
    Nat.mod_mod_of_dvd x (pow_dvd_pow 10 h)]

lemma trimmed_window_bound (y w b : ℕ) :
    (Nat.digits 10 ((y % 10 ^ w).divMaxPow 10 % 10 ^ b)).count 6 ≤
      (Nat.digits 10 (y.divMaxPow 10 % 10 ^ b)).count 6 := by
  rw [strip_truncate,swap_windows]
  have h := digit_split (w - padicValNat 10 y) (y.divMaxPow 10 % 10 ^ b)
  omega

/-- A block certificate keeps only the product modulo a power of ten. Its decimal scanner stops after finding 25 sixes. The short-circuit scanner is adapted from the merged sibling proof OeisA72200.conjecture.R1.H1, as published in PR #56910. -/
lemma checked_block (length start width : ℕ) :
    let scan : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun _ need => Nat.beq need 0) (fun _ prev x need => bif Nat.beq need 0 then true else
        prev (x / 10) (bif Nat.beq (x % 10) 6 then need - 1 else need))
    let test := fun r : ℕ => scan 600 (r.divMaxPow 10 % 10 ^ 600) 25
    let run : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ prev n x => let y := (x * (n + 1)) % 10 ^ width
                          bif test y then prev (n + 1) y else false)
    run length start ((start.factorialBinarySplitting.divMaxPow 10) % 10 ^ width) = true →
      ∀ k, start < k → k ≤ start + length → 25 ≤ (Nat.digits 10 (k.factorial.divMaxPow 10 % 10 ^ 600)).count 6 := by
  intro scan test run cert
  have hs : ∀ f x need, scan f x need = true → need ≤ (Nat.digits 10 x).count 6 := by
    intro f
    induction f with
    | zero => intro x need h; have := Nat.eq_of_beq_eq_true h; omega
    | succ f ih =>
      intro x need h
      change (bif Nat.beq need 0 then true else scan f (x / 10) (bif Nat.beq (x % 10) 6 then need - 1 else need)) = true at h
      cases h0 : Nat.beq need 0
      · rw [h0,cond_false] at h
        have hj := ih _ _ h
        rw [digit_step]
        cases h6 : Nat.beq (x % 10) 6
        · rw [h6,cond_false] at hj; omega
        · rw [h6,cond_true] at hj; rw [if_pos (Nat.eq_of_beq_eq_true h6)]; omega
      · have := Nat.eq_of_beq_eq_true h0; omega
  have ht : ∀ r, test r = true → 25 ≤ (Nat.digits 10 (r.divMaxPow 10 % 10 ^ 600)).count 6 := by
    intro r h; exact hs 600 _ 25 h
  have sound : ∀ len n y z, run len n (y % 10 ^ width) = true → y * 10 ^ z = n.factorial →
      ∀ k, n < k → k ≤ n + len → 25 ≤ (Nat.digits 10 (k.factorial.divMaxPow 10 % 10 ^ 600)).count 6 := by
    intro len
    induction len with
    | zero => intro n y z _ _ k hk hl; omega
    | succ len ih =>
      intro n y z check hy k hk hl
      change (bif test ((y % 10 ^ width * (n + 1)) % 10 ^ width) then
        run len (n + 1) ((y % 10 ^ width * (n + 1)) % 10 ^ width) else false) = true at check
      rw [Nat.mod_mul_mod] at check
      cases good : test (y * (n + 1) % 10 ^ width)
      · simp [good] at check
      · rw [good,cond_true] at check
        have hnext : (y * (n + 1)) * 10 ^ z = (n + 1).factorial := by
          rw [Nat.mul_right_comm,hy,Nat.factorial_succ,Nat.mul_comm]
        by_cases hkn : k = n + 1
        · rw [hkn,← hnext,Nat.mul_comm (y * (n + 1)) (10 ^ z),Nat.divMaxPow_base_pow_mul (by decide : 10 ≠ 0)]
          exact (ht _ good).trans (trimmed_window_bound (y * (n + 1)) width 600)
        · exact ih (n+1) (y*(n+1)) z check hnext k (by omega) (by omega)
  rw [← Nat.factorial_eq_factorialBinarySplitting] at cert
  exact sound length start (start.factorial.divMaxPow 10) (padicValNat 10 start.factorial) cert (Nat.divMaxPow_mul_pow_padicValNat _ _)

-- Ten blocks extend the checked range using only 600 low digits after stripping trailing zeros.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma initial_block (j : ℕ) (hj : j < 10) : ∀ k : ℕ, 10000 + 1000 * j < k →
    k ≤ 10000 + 1000 * j + 1000 → 25 ≤ (Nat.digits 10 (k.factorial.divMaxPow 10 % 10 ^ 600)).count 6 := by
  interval_cases j <;> exact checked_block 1000 _ 1000 (by decide +kernel)

lemma initial_range (k : ℕ) (hl : 10000 < k) (hu : k ≤ 20000) :
    25 ≤ (Nat.digits 10 k.factorial).count 6 := by
  have h := initial_block ((k - 10001) / 1000) (by omega) k (by omega) (by omega)
  have hd := digit_split 600 (k.factorial.divMaxPow 10)
  have hz := digit_unshift (k.factorial.divMaxPow 10) (padicValNat 10 k.factorial)
  rw [Nat.divMaxPow_mul_pow_padicValNat] at hz
  omega


lemma valuation_bounds (n : ℕ) :
    n / 2 ≤ padicValNat 2 n.factorial ∧ 4 * padicValNat 5 n.factorial ≤ n := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := padicValNat_factorial_mul_add (p := 2) (n / 2) (n := n % 2) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, padicValNat_factorial_mul] at h
  have h5 := sub_one_mul_padicValNat_factorial (p := 5) n
  constructor <;> omega

lemma zero_exponent (n : ℕ) : padicValNat 10 n.factorial = padicValNat 5 n.factorial := by
  have h := valuation_bounds n
  have hp2 : 2 ^ padicValNat 5 n.factorial ∣ n.factorial :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) n.factorial_ne_zero).mpr (by omega)
  have cop : (2 ^ padicValNat 5 n.factorial).Coprime (5 ^ padicValNat 5 n.factorial) :=
    ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  apply Nat.le_antisymm
  · apply (Nat.pow_dvd_iff_le_padicValNat (by decide : 5 ≠ 1) n.factorial_ne_zero).mp
    exact (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans pow_padicValNat_dvd
  · apply (Nat.pow_dvd_iff_le_padicValNat (by decide : 10 ≠ 1) n.factorial_ne_zero).mp
    rw [show (10 : ℕ) = 2 * 5 by decide,mul_pow]
    exact cop.mul_dvd_of_dvd_of_dvd hp2 pow_padicValNat_dvd

lemma stripped_twos (n w : ℕ) (hw : 4 * w + 4 ≤ n) : 2 ^ w ∣ n.factorial.divMaxPow 10 := by
  have h := valuation_bounds n
  have hv : n.factorial.divMaxPow 10 ≠ 0 := by
    intro hz
    have hy := Nat.divMaxPow_mul_pow_padicValNat 10 n.factorial
    rw [hz,zero_mul] at hy
    exact n.factorial_ne_zero hy.symm
  have hval := congrArg (padicValNat 2) (Nat.pow_padicValNat_mul_divMaxPow 10 n.factorial)
  have hten : padicValNat 2 10 = 1 := by
    change padicValNat 2 (2 * 5) = 1
    rw [padicValNat_base_mul (by decide) (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
  rw [padicValNat.mul (by positivity) hv, padicValNat.pow, hten, mul_one,zero_exponent] at hval
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hv).mpr (by omega)

/-- The normalized residue modulo a power of five determines the whole zero-stripped decimal window. -/
lemma suffix_from_five (n w r : ℕ) (hw : 4*w + 4 ≤ n) (hr : r < 5 ^ w)
    (hres : 2 ^ (w + padicValNat 5 n.factorial) * r ≡ n.factorial.divMaxPow 5 [MOD 5 ^ w]) :
    n.factorial.divMaxPow 10 % 10 ^ w = 2 ^ w * r := by
  let z := padicValNat 5 n.factorial
  let v := n.factorial.divMaxPow 10
  have eq : 5 ^ z * (2 ^ z * v) = 5 ^ z * n.factorial.divMaxPow 5 := by
    rw [Nat.pow_padicValNat_mul_divMaxPow]
    calc
      _ = (2 * 5) ^ z * v := by rw [mul_pow]; ring
      _ = n.factorial := by change 10 ^ padicValNat 5 n.factorial * _ = _; rw [← zero_exponent]; exact Nat.pow_padicValNat_mul_divMaxPow _ _
  have unit : 2 ^ z * v = n.factorial.divMaxPow 5 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ z) eq
  obtain ⟨t, ht⟩ := stripped_twos n w hw
  change v = 2 ^ w * t at ht
  have res : (2 ^ (w + z)) * r ≡ (2 ^ (w + z)) * t [MOD 5 ^ w] := by
    calc
      _ ≡ n.factorial.divMaxPow 5 [MOD 5 ^ w] := hres
      _ = (2 ^ (w + z)) * t := by rw [← unit,ht,pow_add]; ring
  have cop : (5 ^ w).Coprime (2 ^ (w + z)) := ((by decide : Nat.Coprime 5 2).pow_left _).pow_right _
  have hrt := Nat.ModEq.cancel_left_of_coprime cop res
  change r % 5 ^ w = t % 5 ^ w at hrt
  rw [Nat.mod_eq_of_lt hr] at hrt
  change v % 10 ^ w = _
  rw [ht,show (10 : ℕ) = 2 * 5 by decide,mul_pow,Nat.mul_mod_mul_left,← hrt]

lemma five_unit_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divMaxPow 5 = a.divMaxPow 5 * b.divMaxPow 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := Nat.pow_padicValNat_mul_divMaxPow 5 (a*b)
  rw [padicValNat.mul ha hb] at hm
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ (padicValNat 5 a + padicValNat 5 b))
  calc
    _ = a*b := hm
    _ = (5 ^ padicValNat 5 a * a.divMaxPow 5) * (5 ^ padicValNat 5 b * b.divMaxPow 5) := by rw [Nat.pow_padicValNat_mul_divMaxPow,Nat.pow_padicValNat_mul_divMaxPow]
    _ = _ := by rw [pow_add]; ring

/-- One step of the five-adic recurrence used to compute a decimal suffix without forming the factorial. -/
lemma residue_step (n w r next : ℕ)
    (hold : 2 ^ (w + padicValNat 5 n.factorial) * r ≡ n.factorial.divMaxPow 5 [MOD 5 ^ w])
    (hnext : 2 ^ padicValNat 5 (n+1) * next ≡ r * (n+1).divMaxPow 5 [MOD 5 ^ w]) :
    2 ^ (w + padicValNat 5 (n+1).factorial) * next ≡ (n+1).factorial.divMaxPow 5 [MOD 5 ^ w] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.factorial_succ, padicValNat.mul (by omega) n.factorial_ne_zero, five_unit_mul _ _ (by omega) n.factorial_ne_zero]
  calc
    _ = 2 ^ (w + padicValNat 5 n.factorial) * (2 ^ padicValNat 5 (n+1) * next) := by simp only [pow_add]; ring
    _ ≡ 2 ^ (w + padicValNat 5 n.factorial) * (r * (n+1).divMaxPow 5) [MOD 5 ^ w] := hnext.mul_left _
    _ = (n+1).divMaxPow 5 * (2 ^ (w + padicValNat 5 n.factorial) * r) := by ring
    _ ≡ _ [MOD 5 ^ w] := hold.mul_left _

lemma halve_residue (w r : ℕ) : 2 * ((r + r % 2 * 5 ^ w) / 2) ≡ r [MOD 5 ^ w] := by
  have hone : 5 ^ w % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have heven : (r + r % 2 * 5 ^ w) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod (r % 2), hone]; simp only [Nat.mod_mod, mul_one]; omega
  have hexact : 2 * ((r + r % 2 * 5 ^ w)/2) = r + r % 2 * 5 ^ w := by omega
  rw [hexact]; simp [Nat.ModEq]


/-- A bounded modular computation on the last 800 digits remaining after all trailing zeros are removed. -/
def H1 : Prop := ∀ k : ℕ, 20000 < k → k ≤ 1000000 →
  25 ≤ (Nat.digits 10 (k.factorial.divMaxPow 10 % 10 ^ 800)).count 6

/-- At an index isolated on the right, test only the middle digits after the two outer windows have been screened. -/
def H2 : Prop := ∀ k : ℕ, 1000000 < k →
  let v := k.factorial.divMaxPow 10
  let top := v / 10 ^ 800
  let t := Nat.log 10 top + 1 - 32
  let outer := (Nat.digits 10 (v % 10 ^ 800)).count 6 + (Nat.digits 10 (top / 10 ^ t)).count 6
  outer ≤ 24 →
  (∀ i : ℕ, 0 < i → i ≤ 25 → (Nat.digits 10 (v * (k + 1).ascFactorial i)).count 6 ≠ 24) →
  (Nat.digits 10 (top % 10 ^ t)).count 6 ≠ 24 - outer

lemma unshifted_factorial (k : ℕ) : (Nat.digits 10 k.factorial).count 6 =
    (Nat.digits 10 (k.factorial.divMaxPow 10)).count 6 := by
  simpa only [Nat.divMaxPow_mul_pow_padicValNat] using
    digit_unshift (k.factorial.divMaxPow 10) (padicValNat 10 k.factorial)

lemma unshifted_product (k i : ℕ) :
    (Nat.digits 10 (k.factorial.divMaxPow 10 * (k + 1).ascFactorial i)).count 6 =
      (Nat.digits 10 (k + i).factorial).count 6 := by
  let x := k.factorial.divMaxPow 10 * (k + 1).ascFactorial i
  have h : x * 10 ^ padicValNat 10 k.factorial = (k + i).factorial := by
    dsimp [x]; rw [Nat.mul_right_comm, Nat.divMaxPow_mul_pow_padicValNat, Nat.factorial_mul_ascFactorial]
  exact h ▸ (digit_unshift x (padicValNat 10 k.factorial)).symm

theorem main : H1 → H2 → OMA.R_OeisA72200_conjecture_R1.H2 := by
  intro hfinite htail k hk bad
  by_cases hstart : k ≤ 20000
  · have := initial_range k hk hstart; omega
  by_cases hsmall : k ≤ 1000000
  · have h := hfinite k (by omega) hsmall
    have hs := digit_split 800 (k.factorial.divMaxPow 10)
    rw [unshifted_factorial] at bad
    omega
  · obtain ⟨m, hm, hrun⟩ := rich_runs 25 25 k
    obtain ⟨x, hx, he, hafter⟩ := last_before_run
      (fun n => (Nat.digits 10 n.factorial).count 6 = 24) 25 k m bad hm
      (fun i hi heq => by have := hrun i hi; omega)
    change (Nat.digits 10 x.factorial).count 6 = 24 at he
    rw [unshifted_factorial] at he
    let v := x.factorial.divMaxPow 10
    let top := v / 10 ^ 800
    let t := Nat.log 10 top + 1 - 32
    have hw := digit_split 800 v
    have ht := digit_split t top
    change (Nat.digits 10 v).count 6 = 24 at he
    change _ = _ + (Nat.digits 10 top).count 6 at hw
    let lo := (Nat.digits 10 (v % 10 ^ 800)).count 6
    let hi := (Nat.digits 10 (top / 10 ^ t)).count 6
    let mid := (Nat.digits 10 (top % 10 ^ t)).count 6
    change (Nat.digits 10 v).count 6 = lo + (Nat.digits 10 top).count 6 at hw
    change (Nat.digits 10 top).count 6 = mid + hi at ht
    have houter : lo + hi ≤ 24 := by omega
    have hmid : mid = 24 - (lo + hi) := by omega
    apply htail x (by omega) houter
    · intro i hi hl
      rw [unshifted_product]
      exact hafter i hi hl
    · exact hmid

end OMA.R_OeisA72200_conjecture_R1_H2_R1
