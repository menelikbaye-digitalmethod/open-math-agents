import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R2.H1.
Credit: @RainRat

For z = 257, 32 ∣ e, 3, 5, 7, 13 ∣ n and ¬ 19 ∣ n (¬ 31 ∣ n), we prove a ≤ 23.
Assumes 24 ≤ a for contradiction (and 4 ≤ e from 32 ∣ e and 2 ≤ e), uses
3 ∣ p + 1 → p = 5 from uniqueness of odd child suppliers, and closes the six
frontier leaves (on 79, 103, 127, 631, 1663) via master_gen, mersenne_bound,
fiber_bound, zleaf_bound, M_up lower bounds, and kernel-checked child witnesses.
-/

namespace OMA.Proof257No19No31

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound fiber_bound zleaf_bound
   two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
   one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kk_le table_close)

private theorem only_core_257 {e : ℕ} (c : ℕ) (hc : c.Prime) (hdiv : c ∣ 257 ^ e) :
    c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
    (hc.dvd_of_dvd_pow hdiv))

private structure Ctx (P : Finset ℕ) (a e : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  ha : 24 ≤ a
  he : 4 ≤ e
  E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p
  hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  hS3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  hS6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hMod3 : ∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p + 1
  hlt2 : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2

private theorem prod_lt_two {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hZ : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
  have hcast : ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * (257 : ℚ) ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have eProd : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [Finset.prod_div_distrib]
  have hEq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) *
      ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) = 2 := by
    rw [eProd]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hX1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) := by
    have ha1 : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    have he1 : (0 : ℚ) < 1 / (257 : ℚ) ^ e := by positivity
    nlinarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [eProd]
    exact div_nonneg (Finset.prod_nonneg fun p _ => by positivity) hY.le
  nlinarith

private theorem not_mem_of_M_up {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (F : List ℕ) (hFn : F.Nodup) (hFP : ∀ f ∈ F, f ∈ P) (M : ℕ) (hM : 1 ≤ M)
    (hLB : (2 : ℚ) ≤ (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod * (((M : ℚ) + 1) / M)) :
    ∀ q ∈ P, q ∉ F → M < q := by
  classical
  intro q hq hqF
  by_contra hqM
  have hle : q ≤ M := by omega
  have hq0 : 0 < q := (ctx.hP q hq).1.pos
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq0
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hqqM : (((M : ℚ) + 1) / M) ≤ (((q : ℚ) + 1) / q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q : ℚ) ≤ M := by exact_mod_cast hle
    nlinarith
  have hF0 : (0 : ℚ) ≤ (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    positivity
  have hsub : insert q F.toFinset ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq
    · exact hFP x (List.mem_toFinset.mp hx)
  have hqnot : q ∉ F.toFinset := fun h => hqF (List.mem_toFinset.mp h)
  have hFprod : (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod =
      ∏ f ∈ F.toFinset, (((f : ℚ) + 1) / (f : ℚ)) := by
    rw [List.prod_toFinset (f := fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ)) hFn]
  have hIns : (2 : ℚ) ≤ ∏ p ∈ insert q F.toFinset, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [Finset.prod_insert hqnot, ← hFprod, mul_comm]
    exact hLB.trans (mul_le_mul_of_nonneg_left hqqM hF0)
  have hUpper : ∏ p ∈ insert q F.toFinset, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro x _; positivity
    · intro x hx _
      have hx0 : (0 : ℚ) < x := by exact_mod_cast (ctx.hP x hx).1.pos
      rw [one_le_div hx0]
      linarith
  linarith [ctx.hlt2]

private inductive Wit
  | hit : Wit
  | excl : Wit
  | mup : Wit
  | mod3 : Wit
  | comp (d : ℕ) : Wit
  | ltC (r : ℕ) : Wit
  | sq (r : ℕ) : Wit
  | facExcl (r : ℕ) : Wit
  | facMup (r : ℕ) : Wit
  | facUsed (r f : ℕ) : Wit
  deriving DecidableEq

private def smallPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 59, 67, 71, 79, 83, 97, 101, 103, 107, 109, 113, 127, 139, 229]

private theorem smallPrimes_ok : ∀ r ∈ smallPrimes, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
  intro r hr
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkWit (c M : ℕ) (excl forc hits : List ℕ) (t : ℕ) : Wit → Bool
  | .hit => decide ((2 * c * t - 1) ∈ hits)
  | .excl => decide ((2 * c * t - 1) ∈ excl)
  | .mup => decide (2 * c * t - 1 ≤ M) && decide ((2 * c * t - 1) ∉ forc)
  | .mod3 => decide ((2 * c * t - 1) % 3 = 2) && decide (2 * c * t - 1 ≠ 5)
  | .comp d => decide (1 < d) && decide (d < 2 * c * t - 1) && decide ((2 * c * t - 1) % d = 0)
  | .ltC r => decide (r ∈ smallPrimes) && decide (r < c) && decide ((2 * c * t) % r = 0)
  | .sq r => decide (r ∈ smallPrimes) && decide ((2 * c * t) % (r * r) = 0)
  | .facExcl r => decide (r ∈ smallPrimes) && decide (r ∈ excl) && decide ((2 * c * t) % r = 0)
  | .facMup r => decide (r ∈ smallPrimes) && decide (r ≤ M) && decide (r ∉ forc) && decide ((2 * c * t) % r = 0)
  | .facUsed r f => decide (r ∈ smallPrimes) && decide (f ∈ forc) && decide (f ≠ 2 * c * t - 1) &&
      decide ((f + 1) % r = 0) && decide ((2 * c * t) % r = 0)

private def checkAux (c M : ℕ) (excl forc hits : List ℕ) : ℕ → List Wit → Bool
  | _, [] => true
  | t, w :: ws => checkWit c M excl forc hits t w && checkAux c M excl forc hits (t + 1) ws

private theorem checkAux_sound {c M : ℕ} {excl forc hits : List ℕ} {t : ℕ} {ws : List Wit}
    (hchk : checkAux c M excl forc hits t ws = true) :
    ∀ k : ℕ, t ≤ k → k < t + ws.length → ∃ w, checkWit c M excl forc hits k w = true := by
  induction ws generalizing t with
  | nil =>
    intro k hk1 hk2
    simp at hk2
    omega
  | cons w ws ih =>
    intro k hk1 hk2
    simp only [checkAux, Bool.and_eq_true] at hchk
    by_cases hkt : k = t
    · subst k
      exact ⟨w, hchk.1⟩
    · simp only [List.length_cons] at hk2
      exact ih hchk.2 k (by omega) (by omega)

private theorem checkWit_sound {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    {c M : ℕ} {excl forc hits : List ℕ}
    (hF : ∀ f ∈ forc, f ∈ P) (hM : ∀ p ∈ P, p ∉ forc → M < p) (hE : ∀ y ∈ excl, y ∉ P)
    {p t : ℕ} (hp : p ∈ P) (_ht : 1 ≤ t) (hpt : p + 1 = 2 * c * t)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
    {w : Wit} (hw : checkWit c M excl forc hits t w = true) :
    p ∈ hits := by
  have hp1 : 2 * c * t - 1 = p := by omega
  have hp2 : 2 * c * t = p + 1 := hpt.symm
  cases w with
  | hit =>
    simp only [checkWit, decide_eq_true_eq, hp1] at hw
    exact hw
  | excl =>
    simp only [checkWit, decide_eq_true_eq, hp1] at hw
    exact (hE p hw hp).elim
  | mup =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    have := hM p hp hw.2
    omega
  | mod3 =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    exact (ctx.hMod3 p hp hw.2 (by omega)).elim
  | comp d =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    have hd : d ∣ p := Nat.dvd_of_mod_eq_zero hw.2
    rcases (ctx.hP p hp).1.eq_one_or_self_of_dvd d hd with h1 | h2 <;> omega
  | ltC r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1
    have hcr := hl r hr hr2 (by simp [hrz]) (Nat.dvd_of_mod_eq_zero hw.2)
    omega
  | sq r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1
    exact (ctx.hS6 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2)).elim
  | facExcl r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1
    exact (hE r hw.1.2 (ctx.hS1 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2))).elim
  | facMup r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1.1
    have hrP := ctx.hS1 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2)
    have := hM r hrP hw.1.2
    omega
  | facUsed r f =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1.1.1
    have hfP := hF f hw.1.1.1.2
    have hfp := ctx.hS3 r hr hr2 hrz f hfP p hp (Nat.dvd_of_mod_eq_zero hw.1.2) (Nat.dvd_of_mod_eq_zero hw.2)
    exact (hw.1.1.2 hfp).elim

private theorem cert_step {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    {c M : ℕ} {excl forc hits : List ℕ} (ws : List Wit) (B : ℕ) {β : ℕ → ℚ} {val : ℚ}
    (hdata : c.Prime ∧ c ≠ 2 ∧ 2 ≤ B)
    (hF : ∀ f ∈ forc, f ∈ P) (hM : ∀ p ∈ P, p ∉ forc → M < p) (hE : ∀ y ∈ excl, y ∉ P)
    (hLen : B ≤ 2 * c * (ws.length + 1) - 1)
    (hChk : checkAux c M excl forc hits 1 ws = true)
    (hBeta : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hTail : (1 + 1 / (c : ℚ)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ≤ val)
    (hHits : ∀ h ∈ hits, (1 + 1 / (c : ℚ)) * β h ≤ val)
    {p : ℕ} (hp : p ∈ P) (hd : c ∣ p + 1)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) :
    (1 + 1 / (c : ℚ)) * β p ≤ val := by
  obtain ⟨hc, hc2, hB2⟩ := hdata
  by_cases hbig : B ≤ p
  · have hb1 : β p ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) :=
      (hBeta p hp).2.trans (B_anti hB2 hbig)
    exact (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans hTail
  · have h2 : 2 ∣ p + 1 := by
      rcases (ctx.hP p hp).1.eq_two_or_odd with h | h
      · exact absurd h (ctx.hP p hp).2
      · omega
    have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
    have hp3 : 3 ≤ p := by
      have := (ctx.hP p hp).1.two_le
      have := (ctx.hP p hp).2
      omega
    have hc0 : 0 < c := hc.pos
    have ht1 : 1 ≤ t := by
      by_contra hcon
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hc1 : 1 ≤ 2 * c * (ws.length + 1) := by nlinarith
    have hltmul : 2 * c * t < 2 * c * (ws.length + 1) := by omega
    have htw : t < 1 + ws.length := by
      have := Nat.lt_of_mul_lt_mul_left hltmul
      omega
    obtain ⟨w, hw⟩ := checkAux_sound hChk t ht1 htw
    have hphit := checkWit_sound ctx hF hM hE hp ht1 ht hl hw
    exact hHits p hphit

private theorem kill_simple {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e) (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen ctx.hP (only_core_257 (e := e)) (by positivity) ctx.E β hB h4
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hB x (hLP hx)).1
  have hmers : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx; exact (ctx.hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
      refine two_pow_of_no_odd_prime (fun r hr hr2 hrdiv => ?_)
      have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
      exact hdiv (hrz ▸ hrdiv)
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, (hB x (hLP hxL)).2⟩
    · exact h1
  let Lz := L.filter (fun x => 257 ∣ x + 1)
  have hform : ∀ x ∈ Lz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hxL c hc hc2 hcd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (ctx.hP x (hLP hxL)).1.odd_of_ne_two (ctx.hP x (hLP hxL)).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hxz)) (by decide)
  have hLz1 : ∏ x ∈ Lz.filter (fun x => ¬ 257 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (2056 : ℚ) / 2054 := by
    refine (fiber_bound (u := 2056) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num)
    obtain ⟨hx1, hnsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj1 : j = 1 := by
      by_contra hne
      apply hnsq
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    rw [hj1, pow_one] at hkj
    have hxP := ctx.hP x (hLP (Finset.mem_filter.mp hx1).1)
    have hxp := hxP.1
    have hk4 : 4 ≤ k := by
      by_contra hlt
      interval_cases k
      · norm_num at hkj; have : x = 513 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 1027 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 2055 := by omega
        subst this; norm_num at hxp
    refine ⟨k - 3, by omega, ?_⟩
    rw [hkj]
    have hpow : 2 ^ k = 2 ^ (k - 3) * 2 ^ 3 := by
      rw [← pow_add, show k - 3 + 3 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  have hLz2 : ∏ x ∈ Lz.filter (fun x => 257 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)) := by
    refine zleaf_bound (z := 257) (by norm_num) 2 (by norm_num) _ (fun x hx => ?_)
    obtain ⟨hx1, hsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, j, hk, ?_, hkj⟩
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    rw [hkj, pow_one, pow_two] at hsq
    have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq
    exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
  have hZβ : ∏ x ∈ Lz, β x ≤ (2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)) := by
    have hle : ∏ x ∈ Lz, β x ≤ ∏ x ∈ Lz, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp hx).1)).2)
    refine hle.trans ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Lz (fun x => 257 ^ 2 ∣ x + 1), mul_comm]
    exact mul_le_mul hLz1 hLz2
      (Finset.prod_nonneg fun x hx => B_nonneg (ctx.hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le)
      (by norm_num)
  have hM0 : 0 ≤ β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    obtain ⟨a3, a7, a31, a127⟩ := h1
    positivity
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ Lz, β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hX : ∏ x ∈ L, β x ≤ (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
      ((2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hmers hZβ hZ0 hM0
  have hmain := hprod.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact table_close ctx.ha hmain (by positivity) (kk_le (by norm_num) (le_refl 257) ctx.he)
    hM0 (by positivity) le_rfl hnum

private theorem kill_sharp {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e) (β : ℕ → ℚ)
    (h31P : 31 ∉ P) (h127P : 127 ∉ P)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 4111 ∧ 1 ≤ β 16447)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 8191 * (65536 / 65534)) *
        (β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
          ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen ctx.hP (only_core_257 (e := e)) (by positivity) ctx.E β hB h4
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hB x (hLP hx)).1
  let Lm := L.filter (fun x => ¬ 257 ∣ x + 1)
  have hLmForm : ∀ x ∈ Lm, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
    refine two_pow_of_no_odd_prime (fun r hr hr2 hrdiv => ?_)
    have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
    exact hdiv (hrz ▸ hrdiv)
  have hLmSmall : ∏ x ∈ Lm.filter (fun x => x < 131071), β x ≤ β 3 * β 7 * β 8191 := by
    have hsub : Lm.filter (fun x => x < 131071) ⊆ ({3, 7, 8191} : Finset ℕ) := by
      intro x hx
      obtain ⟨hxM, hlt⟩ := Finset.mem_filter.mp hx
      have hxL := (Finset.mem_filter.mp hxM).1
      have hxp := (ctx.hP x (hLP hxL)).1
      obtain ⟨k, hk⟩ := hLmForm x hxM
      by_cases h8 : x < 8191
      · rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_small hxp hk h8 with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd (hLP hxL) h31P
        · exact absurd (hLP hxL) h127P
      · have hklo : 13 ≤ k := by
          by_contra hcon
          have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hkhi : k < 17 := by
          by_contra hcon
          have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k
        · have hxval : x = 8191 := by norm_num at hk; omega
          subst hxval; simp
        · have hxval : x = 16383 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
        · have hxval : x = 32767 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
        · have hxval : x = 65535 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hpos i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1)
    have eProd : ∏ q ∈ ({3, 7, 8191} : Finset ℕ), β q = β 3 * β 7 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eProd] at h
  have hLmTail : ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), β x ≤ (65536 : ℚ) / 65534 := by
    have hle : ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), β x ≤
        ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
    refine hle.trans ((fiber_bound (u := 65536) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hxM, hge⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk⟩ := hLmForm x hxM
    have hk17 : 17 ≤ k := by
      by_contra hcon
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨k - 16, by omega, ?_⟩
    rw [hk]
    have hpow : 2 ^ k = 2 ^ (k - 16) * 2 ^ 16 := by
      rw [← pow_add, show k - 16 + 16 = k by omega]
    rw [hpow]
    rfl
  have hmers : ∏ x ∈ Lm, β x ≤ β 3 * β 7 * β 8191 * (65536 / 65534) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lm (fun x => x < 131071) β]
    exact mul_le_mul hLmSmall hLmTail
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by obtain ⟨a3, a7, a8191, _⟩ := h1; positivity)
  let Lz := L.filter (fun x => 257 ∣ x + 1)
  have hform : ∀ x ∈ Lz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hxL c hc hc2 hcd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (ctx.hP x (hLP hxL)).1.odd_of_ne_two (ctx.hP x (hLP hxL)).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hxz)) (by decide)
  let Lz1 := Lz.filter (fun x => ¬ 257 ^ 2 ∣ x + 1)
  have hLz1Form : ∀ x ∈ Lz1, ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * 257 := by
    intro x hx
    obtain ⟨hx1, hnsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj1 : j = 1 := by
      by_contra hne
      apply hnsq
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    exact ⟨k, hk, by simpa [hj1] using hkj⟩
  have hLz1Small : ∏ x ∈ Lz1.filter (fun x => x < 263167), β x ≤ β 4111 * β 16447 := by
    have hsub : Lz1.filter (fun x => x < 263167) ⊆ ({4111, 16447} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx1, hlt⟩ := Finset.mem_filter.mp hx
      have hxL := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hxp := (ctx.hP x (hLP hxL)).1
      obtain ⟨k, hk, heq⟩ := hLz1Form x hx1
      have hk10 : k < 10 := by
        by_contra hcon
        have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 10 * 257 ≤ 2 ^ k * 257 := Nat.mul_le_mul_right _ this
        omega
      interval_cases k <;> norm_num at heq
      · have hxval : x = 513 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 1027 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 2055 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 4111 := by omega
        subst hxval; simp
      · have hxval : x = 8223 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 16447 := by omega
        subst hxval; simp
      · have hxval : x = 32895 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 65791 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 131583 := by omega
        subst hxval; exfalso; norm_num at hxp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hpos i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2)
    rwa [Finset.prod_pair (by decide : (4111 : ℕ) ≠ 16447)] at h
  have hLz1Tail : ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), β x ≤ (131584 : ℚ) / 131582 := by
    have hle : ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), β x ≤
        ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans ((fiber_bound (u := 131584) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hx1, hge⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, heq⟩ := hLz1Form x hx1
    have hk10 : 10 ≤ k := by
      by_contra hcon
      have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k * 257 ≤ 2 ^ 9 * 257 := Nat.mul_le_mul_right _ this
      omega
    refine ⟨k - 9, by omega, ?_⟩
    rw [heq]
    have hpow : 2 ^ k = 2 ^ (k - 9) * 2 ^ 9 := by
      rw [← pow_add, show k - 9 + 9 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  let Lz23 := Lz.filter (fun x => 257 ^ 2 ∣ x + 1)
  have hLz2 : ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), β x ≤ (264196 : ℚ) / 264194 := by
    have hle : ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), β x ≤
        ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans ((fiber_bound (u := 264196) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hx23, hnsq3⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hsq2⟩ := Finset.mem_filter.mp hx23
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj2 : j = 2 := by
      have hjge : 2 ≤ j := by
        by_contra hlt
        have hj1 : j = 1 := by omega
        subst hj1
        rw [hkj, pow_one, pow_two] at hsq2
        have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq2
        exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
      by_contra hne
      apply hnsq3
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    rw [hj2] at hkj
    have hxL := (Finset.mem_filter.mp hx1).1
    have hxp := (ctx.hP x (hLP hxL)).1
    have hk3 : 3 ≤ k := by
      by_contra hlt
      interval_cases k
      · norm_num at hkj; have : x = 132097 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 264195 := by omega
        subst this; norm_num at hxp
    refine ⟨k - 2, by omega, ?_⟩
    rw [hkj]
    have hpow : 2 ^ k = 2 ^ (k - 2) * 2 ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  have hLz3 : ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), β x ≤
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    have hle : ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), β x ≤
        ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans (zleaf_bound (z := 257) (by norm_num) 3 (by norm_num) _ (fun x hx => ?_))
    obtain ⟨hx23, hsq3⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, _⟩ := Finset.mem_filter.mp hx23
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, j, hk, ?_, hkj⟩
    by_contra hlt
    have : 257 ^ 3 ∣ 2 ^ k * 257 ^ j := hkj ▸ hsq3
    have hj2 : j ≤ 2 := by omega
    interval_cases j
    · rw [show (257 : ℕ) ^ 3 = 257 ^ 2 * 257 by ring, pow_one] at this
      have hd : 257 ^ 2 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) this
      have hd1 : 257 ∣ 2 ^ k := (dvd_pow_self 257 (by norm_num : 2 ≠ 0)).trans hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd1)) (by decide)
    · rw [show (257 : ℕ) ^ 3 = 257 * 257 ^ 2 by ring] at this
      have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) this
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
  have hLz1 : ∏ x ∈ Lz1, β x ≤ β 4111 * β 16447 * (131584 / 131582) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz1 (fun x => x < 263167) β]
    exact mul_le_mul hLz1Small hLz1Tail
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by obtain ⟨_, _, _, a4, a16⟩ := h1; positivity)
  have hLz23 : ∏ x ∈ Lz23, β x ≤ (264196 / 264194) * ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz23 (fun x => 257 ^ 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hLz2 hLz3
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by norm_num)
  have hZβ : ∏ x ∈ Lz, β x ≤ β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz (fun x => 257 ^ 2 ∣ x + 1) β, mul_comm]
    refine (mul_le_mul hLz1 hLz23
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by obtain ⟨_, _, _, a4, a16⟩ := h1; positivity)).trans_eq (by ring)
  have hM0 : 0 ≤ β 3 * β 7 * β 8191 * (65536 / 65534) := by
    obtain ⟨a3, a7, a8191, _⟩ := h1
    positivity
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ Lz, β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hZ0b : (0 : ℚ) ≤ β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    obtain ⟨_, _, _, a4, a16⟩ := h1
    positivity
  have hX : ∏ x ∈ L, β x ≤ (β 3 * β 7 * β 8191 * (65536 / 65534)) *
      (β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
        ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hmers hZβ hZ0 hM0
  have hmain := hprod.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact table_close ctx.ha hmain (by positivity) (kk_le (by norm_num) (le_refl 257) ctx.he)
    hM0 hZ0b le_rfl hnum

private def w_8221 : List Wit :=
  [.comp 41, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_8221_len : 250001 ≤ 2 * 8221 * (w_8221.length + 1) - 1 := by decide +kernel
private theorem w_8221_ok : checkAux 8221 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_8221 = true := by decide

private def w_32887 : List Wit :=
  [.comp 17, .comp 3, .mod3]
private theorem w_32887_len : 250001 ≤ 2 * 32887 * (w_32887.length + 1) - 1 := by decide +kernel
private theorem w_32887_ok : checkAux 32887 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_32887 = true := by decide

private def w_4111 : List Wit :=
  [.hit, .comp 3, .mod3, .hit, .comp 3, .mod3, .comp 67, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .ltC 11, .comp 3, .mod3]
private theorem w_4111_len : 200001 ≤ 2 * 4111 * (w_4111.length + 1) - 1 := by decide +kernel
private theorem w_4111_ok : checkAux 4111 744 [19] [3, 5, 7, 13, 79, 631] [8221, 32887] 1 w_4111 = true := by decide

private def w_16381 : List Wit :=
  [.comp 181, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 13]
private theorem w_16381_len : 250001 ≤ 2 * 16381 * (w_16381.length + 1) - 1 := by decide +kernel
private theorem w_16381_ok : checkAux 16381 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_16381 = true := by decide

private def w_8191 : List Wit :=
  [.hit, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .ltC 5, .comp 3, .mod3]
private theorem w_8191_len : 200001 ≤ 2 * 8191 * (w_8191.length + 1) - 1 := by decide +kernel
private theorem w_8191_ok : checkAux 8191 744 [19] [3, 5, 7, 13, 79, 631] [16381] 1 w_8191 = true := by decide

private def w_16447 : List Wit :=
  [.comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 7]
private theorem w_16447_len : 250001 ≤ 2 * 16447 * (w_16447.length + 1) - 1 := by decide +kernel
private theorem w_16447_ok : checkAux 16447 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_16447 = true := by decide

private def w_L4_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .comp 3, .excl, .mod3, .comp 3, .facMup 11, .mod3,
  .comp 3, .facUsed 7 13, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3]
private theorem w_L4_5_len : 709 ≤ 2 * 5 * (w_L4_5.length + 1) - 1 := by decide +kernel
private theorem w_L4_5_ok : checkAux 5 64 [19, 79, 103, 127] [3, 5, 7, 13] [] 1 w_L4_5 = true := by decide

private def w_L4_13 : List Wit :=
  [.mup, .mup, .mod3, .excl, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .sq 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L4_13_len : 1663 ≤ 2 * 13 * (w_L4_13.length + 1) - 1 := by decide +kernel
private theorem w_L4_13_ok : checkAux 13 64 [19, 79, 103, 127] [3, 5, 7, 13] [] 1 w_L4_13 = true := by decide

private def w_L5_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .mup, .excl, .mup, .mup, .mup, .mup,
  .mup, .facUsed 7 13, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 71, .mod3,
  .comp 3, .facMup 37, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .facMup 83, .mod3,
  .comp 3, .facMup 43, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 23, .mod3, .comp 3, .comp 13, .mod3,
  .comp 3, .comp 11, .mod3, .comp 3, .facMup 101, .mod3, .comp 3]
private theorem w_L5_5_len : 1039 ≤ 2 * 5 * (w_L5_5.length + 1) - 1 := by decide +kernel
private theorem w_L5_5_ok : checkAux 5 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_5 = true := by decide

private def w_L5_13 : List Wit :=
  [.mup, .mup, .mup, .excl, .mup, .mod3, .ltC 7, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .sq 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L5_13_len : 1663 ≤ 2 * 13 * (w_L5_13.length + 1) - 1 := by decide +kernel
private theorem w_L5_13_ok : checkAux 13 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_13 = true := by decide

private def w_L5_127 : List Wit :=
  [.comp 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .ltC 5, .comp 3]
private theorem w_L5_127_len : 3001 ≤ 2 * 127 * (w_L5_127.length + 1) - 1 := by decide +kernel
private theorem w_L5_127_ok : checkAux 127 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_127 = true := by decide

private def w_L6_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .mup, .excl, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .mup, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 71, .mod3,
  .comp 3, .facMup 37, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .facMup 83, .mod3,
  .comp 3, .facMup 43, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 23, .mod3, .comp 3, .comp 13, .mod3,
  .comp 3, .comp 11, .mod3, .comp 3, .facMup 101, .mod3, .comp 3, .facUsed 13 103, .mod3, .comp 3, .facMup 107, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .facMup 113, .mod3, .comp 3, .comp 19, .mod3, .comp 3, .comp 29, .mod3,
  .comp 3, .comp 23, .mod3, .comp 3, .sq 5, .mod3, .comp 3]
private theorem w_L6_5_len : 1279 ≤ 2 * 5 * (w_L6_5.length + 1) - 1 := by decide +kernel
private theorem w_L6_5_ok : checkAux 5 170 [19, 79] [3, 5, 7, 13, 103] [] 1 w_L6_5 = true := by decide

private def w_L6_103 : List Wit :=
  [.comp 5, .comp 3, .mod3]
private theorem w_L6_103_len : 823 ≤ 2 * 103 * (w_L6_103.length + 1) - 1 := by decide +kernel
private theorem w_L6_103_ok : checkAux 103 170 [19, 79] [3, 5, 7, 13, 103] [] 1 w_L6_103 = true := by decide

private def w_L7_79 : List Wit :=
  [.mup, .mup, .mod3, .excl, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .ltC 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 59, .comp 3, .mod3, .comp 41, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 71, .comp 3, .mod3, .ltC 43, .comp 3, .mod3, .comp 13, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .comp 23, .comp 3, .mod3]
private theorem w_L7_79_len : 10111 ≤ 2 * 79 * (w_L7_79.length + 1) - 1 := by decide +kernel
private theorem w_L7_79_ok : checkAux 79 341 [19, 631] [3, 5, 7, 13, 79] [] 1 w_L7_79 = true := by decide

private def w_L7_13 : List Wit :=
  [.mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L7_13_len : 1663 ≤ 2 * 13 * (w_L7_13.length + 1) - 1 := by decide +kernel
private theorem w_L7_13_ok : checkAux 13 341 [19, 631] [3, 5, 7, 13, 79] [] 1 w_L7_13 = true := by decide

private def w_L8a_631 : List Wit :=
  [.comp 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3]
private theorem w_L8a_631_len : 15001 ≤ 2 * 631 * (w_L8a_631.length + 1) - 1 := by decide +kernel
private theorem w_L8a_631_ok : checkAux 631 744 [19, 1663] [3, 5, 7, 13, 79, 631] [] 1 w_L8a_631 = true := by decide

private def w_L8a_13 : List Wit :=
  [.mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .excl, .comp 3, .mod3, .facMup 67, .comp 3, .mod3, .comp 17, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facUsed 79 631, .comp 3, .mod3, .facMup 41, .comp 3, .mod3,
  .comp 47, .comp 3, .mod3, .ltC 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .facMup 97, .comp 3, .mod3, .comp 23, .comp 3, .mod3, .facMup 103, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .facMup 109, .comp 3, .mod3, .comp 41, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .facMup 59, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .facMup 127, .comp 3, .mod3, .comp 31, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 139, .comp 3, .mod3, .facMup 71, .comp 3, .mod3,
  .ltC 5, .comp 3, .mod3, .facMup 37, .comp 3, .mod3, .comp 5, .comp 3, .mod3]
private theorem w_L8a_13_len : 4001 ≤ 2 * 13 * (w_L8a_13.length + 1) - 1 := by decide +kernel
private theorem w_L8a_13_ok : checkAux 13 744 [19, 1663] [3, 5, 7, 13, 79, 631] [] 1 w_L8a_13 = true := by decide

private def w_L8b_631 : List Wit :=
  [.mup, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 61, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 19, .comp 3, .mod3, .comp 107, .comp 3, .mod3,
  .comp 53, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 137, .comp 3, .mod3, .comp 31, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 23, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .ltC 41, .comp 3, .mod3,
  .ltC 5, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 41, .comp 3, .mod3, .comp 313, .comp 3, .mod3,
  .comp 163, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 281, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .comp 5]
private theorem w_L8b_631_len : 150001 ≤ 2 * 631 * (w_L8b_631.length + 1) - 1 := by decide +kernel
private theorem w_L8b_631_ok : checkAux 631 1349 [19] [3, 5, 7, 13, 79, 631, 1663] [] 1 w_L8b_631 = true := by decide

private def w_L8b_1663 : List Wit :=
  [.comp 5, .comp 3, .mod3, .comp 53, .comp 3, .mod3, .comp 31, .comp 3, .mod3, .comp 79, .comp 3, .mod3,
  .ltC 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .comp 23, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 17, .comp 3, .mod3,
  .comp 109, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3]
private theorem w_L8b_1663_len : 150001 ≤ 2 * 1663 * (w_L8b_1663.length + 1) - 1 := by decide +kernel
private theorem w_L8b_1663_ok : checkAux 1663 1349 [19] [3, 5, 7, 13, 79, 631, 1663] [] 1 w_L8b_1663 = true := by decide

private theorem kill_L4 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) (h103nP : 103 ∉ P) (h127nP : 127 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19, 79, 103, 127] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13] : List ℕ) → 64 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13] hFn hFP 64 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 127 then 1 else
    if p = 5 then (71 / 59 : ℚ) else
    if p = 3 then (284 / 177 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; exact h127nP (hp127 ▸ hp)
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; exact h127nP (hc127 ▸ hc)
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L4_5 709 (by norm_num) hFP hM hEnP w_L4_5_len w_L4_5_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L4_13 1663 (by norm_num) hFP hM hEnP w_L4_13_len w_L4_13_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc5, hc3, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L5 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h127P : 127 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) (h103nP : 103 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 127] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 127] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19, 79, 103] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 127] : List ℕ) → 130 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 127] hFn hFP 130 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 5 then (208 / 173 : ℚ) else
    if p = 3 then (832 / 519 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    if p = 127 then (48032 / 47625 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp127 : p = 127
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L5_5 1039 (by norm_num) hFP hM hEnP w_L5_5_len w_L5_5_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L5_13 1663 (by norm_num) hFP hM hEnP w_L5_13_len w_L5_13_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc127 : c = 127
    · subst c
      refine cert_step ctx w_L5_127 3001 (by norm_num) hFP hM hEnP w_L5_127_len w_L5_127_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    exact (hne (by simp [β, hc31, hc5, hc3, hc13, hc7, hc127])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L6 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h103P : 103 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 103] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 103] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19, 79] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl <;> assumption
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 103] : List ℕ) → 170 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 103] hFn hFP 170 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 127 then 1 else
    if p = 5 then (256 / 213 : ℚ) else
    if p = 3 then (1024 / 639 : ℚ) else
    if p = 103 then (416 / 411 : ℚ) else
    if p = 13 then (448 / 411 : ℚ) else
    if p = 7 then (512 / 411 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp103 : p = 103
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L6_5 1279 (by norm_num) hFP hM hEnP w_L6_5_len w_L6_5_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc103 : c = 103
    · subst c
      refine cert_step ctx w_L6_103 823 (by norm_num) hFP hM hEnP w_L6_103_len w_L6_103_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc13 : c = 13
    · subst c
      have hpf : p = 103 := ctx.hS3 13 (by norm_num) (by decide) (by decide) p hp 103 h103P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc5, hc3, hc103, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L7 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h19nP : 19 ∉ P) (h631nP : 631 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19, 631] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl <;> assumption
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79] : List ℕ) → 341 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79] hFn hFP 341 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 127 then 1 else
    if p = 79 then (1024 / 1011 : ℚ) else
    if p = 5 then (2048 / 1685 : ℚ) else
    if p = 3 then (8192 / 5055 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc79 : c = 79
    · subst c
      refine cert_step ctx w_L7_79 10111 (by norm_num) hFP hM hEnP w_L7_79_len w_L7_79_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L7_13 1663 (by norm_num) hFP hM hEnP w_L7_13_len w_L7_13_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc79, hc5, hc3, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L8a {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h631P : 631 ∈ P) (h19nP : 19 ∉ P) (h1663nP : 1663 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19, 1663] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl <;> assumption
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn hFP 744 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 127 then 1 else
    if p = 631 then (1185158 / 1183125 : ℚ) else
    if p = 79 then (240032 / 236625 : ℚ) else
    if p = 5 then (480064 / 394375 : ℚ) else
    if p = 3 then (1920256 / 1183125 : ℚ) else
    if p = 13 then (14007 / 13000 : ℚ) else
    if p = 7 then (2001 / 1625 : ℚ) else
    if p = 8221 then (513879111 / 513812500 : ℚ) else
    if p = 32887 then (513879111 / 513859375 : ℚ) else
    if p = 4111 then (128501028 / 128453125 : ℚ) else
    if p = 16381 then (1023883191 / 1023812500 : ℚ) else
    if p = 8191 then (256002048 / 255953125 : ℚ) else
    if p = 16447 then (257002056 / 256984375 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp631 : p = 631
    · subst p; norm_num [β]
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp8221 : p = 8221
    · subst p; norm_num [β]
    by_cases hp32887 : p = 32887
    · subst p; norm_num [β]
    by_cases hp4111 : p = 4111
    · subst p; norm_num [β]
    by_cases hp16381 : p = 16381
    · subst p; norm_num [β]
    by_cases hp8191 : p = 8191
    · subst p; norm_num [β]
    by_cases hp16447 : p = 16447
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have hFn744 : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP744 : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf; simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP19 : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy; simp at hy; subst hy; exact h19nP
  have hM744 : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn744 hFP744 744 (by norm_num) ?_
    norm_num
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc631 : c = 631
    · subst c
      refine cert_step ctx w_L8a_631 15001 (by norm_num) hFP hM hEnP w_L8a_631_len w_L8a_631_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc79 : c = 79
    · subst c
      have hpf : p = 631 := ctx.hS3 79 (by norm_num) (by decide) (by decide) p hp 631 h631P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L8a_13 4001 (by norm_num) hFP hM hEnP w_L8a_13_len w_L8a_13_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc8221 : c = 8221
    · subst c
      refine cert_step ctx w_8221 250001 (by norm_num) hFP744 hM744 hEnP19 w_8221_len w_8221_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc32887 : c = 32887
    · subst c
      refine cert_step ctx w_32887 250001 (by norm_num) hFP744 hM744 hEnP19 w_32887_len w_32887_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc4111 : c = 4111
    · subst c
      refine cert_step ctx w_4111 200001 (by norm_num) hFP744 hM744 hEnP19 w_4111_len w_4111_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem; simp at hmem
        rcases hmem with rfl | rfl <;> norm_num [β]
    by_cases hc16381 : c = 16381
    · subst c
      refine cert_step ctx w_16381 250001 (by norm_num) hFP744 hM744 hEnP19 w_16381_len w_16381_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc8191 : c = 8191
    · subst c
      refine cert_step ctx w_8191 200001 (by norm_num) hFP744 hM744 hEnP19 w_8191_len w_8191_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem; simp at hmem
        rcases hmem with rfl <;> norm_num [β]
    by_cases hc16447 : c = 16447
    · subst c
      refine cert_step ctx w_16447 250001 (by norm_num) hFP744 hM744 hEnP19 w_16447_len w_16447_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    exact (hne (by simp [β, hc31, hc127, hc631, hc79, hc5, hc3, hc13, hc7, hc8221, hc32887, hc4111, hc16381, hc8191, hc16447])).elim
  have h31nP : 31 ∉ P := fun h => by have := hM 31 h (by simp); omega
  have h127nP : 127 ∉ P := fun h => by have := hM 127 h (by simp); omega
  exact kill_sharp ctx β h31nP h127nP hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L8b {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h631P : 631 ∈ P) (h1663P : 1663 ∈ P) (h19nP : 19 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79, 631, 1663] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79, 631, 1663] : List ℕ), f ∈ P := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy
    simp at hy
    subst hy; exact h19nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631, 1663] : List ℕ) → 1349 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631, 1663] hFn hFP 1349 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then 1 else
    if p = 127 then 1 else
    if p = 631 then (5925079 / 5915625 : ℚ) else
    if p = 79 then (1200016 / 1183125 : ℚ) else
    if p = 5 then (2400032 / 1971875 : ℚ) else
    if p = 3 then (9600128 / 5915625 : ℚ) else
    if p = 1663 then (15600208 / 15590625 : ℚ) else
    if p = 13 then (16800224 / 15590625 : ℚ) else
    if p = 7 then (19200256 / 15590625 : ℚ) else
    if p = 8221 then (513879111 / 513812500 : ℚ) else
    if p = 32887 then (513879111 / 513859375 : ℚ) else
    if p = 4111 then (128501028 / 128453125 : ℚ) else
    if p = 16381 then (1023883191 / 1023812500 : ℚ) else
    if p = 8191 then (256002048 / 255953125 : ℚ) else
    if p = 16447 then (257002056 / 256984375 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp631 : p = 631
    · subst p; norm_num [β]
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp1663 : p = 1663
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp8221 : p = 8221
    · subst p; norm_num [β]
    by_cases hp32887 : p = 32887
    · subst p; norm_num [β]
    by_cases hp4111 : p = 4111
    · subst p; norm_num [β]
    by_cases hp16381 : p = 16381
    · subst p; norm_num [β]
    by_cases hp8191 : p = 8191
    · subst p; norm_num [β]
    by_cases hp16447 : p = 16447
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, *]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have hFn744 : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP744 : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf; simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEnP19 : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy; simp at hy; subst hy; exact h19nP
  have hM744 : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn744 hFP744 744 (by norm_num) ?_
    norm_num
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc631 : c = 631
    · subst c
      refine cert_step ctx w_L8b_631 150001 (by norm_num) hFP hM hEnP w_L8b_631_len w_L8b_631_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc79 : c = 79
    · subst c
      have hpf : p = 631 := ctx.hS3 79 (by norm_num) (by decide) (by decide) p hp 631 h631P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc1663 : c = 1663
    · subst c
      refine cert_step ctx w_L8b_1663 150001 (by norm_num) hFP hM hEnP w_L8b_1663_len w_L8b_1663_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc13 : c = 13
    · subst c
      have hpf : p = 1663 := ctx.hS3 13 (by norm_num) (by decide) (by decide) p hp 1663 h1663P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc8221 : c = 8221
    · subst c
      refine cert_step ctx w_8221 250001 (by norm_num) hFP744 hM744 hEnP19 w_8221_len w_8221_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc32887 : c = 32887
    · subst c
      refine cert_step ctx w_32887 250001 (by norm_num) hFP744 hM744 hEnP19 w_32887_len w_32887_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc4111 : c = 4111
    · subst c
      refine cert_step ctx w_4111 200001 (by norm_num) hFP744 hM744 hEnP19 w_4111_len w_4111_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem; simp at hmem
        rcases hmem with rfl | rfl <;> norm_num [β]
    by_cases hc16381 : c = 16381
    · subst c
      refine cert_step ctx w_16381 250001 (by norm_num) hFP744 hM744 hEnP19 w_16381_len w_16381_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    by_cases hc8191 : c = 8191
    · subst c
      refine cert_step ctx w_8191 200001 (by norm_num) hFP744 hM744 hEnP19 w_8191_len w_8191_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem; simp at hmem
        rcases hmem with rfl <;> norm_num [β]
    by_cases hc16447 : c = 16447
    · subst c
      refine cert_step ctx w_16447 250001 (by norm_num) hFP744 hM744 hEnP19 w_16447_len w_16447_ok hβ ?_ ?_ hp hd hl
      · norm_num [β]
      · simp
    exact (hne (by simp [β, hc31, hc127, hc631, hc79, hc5, hc3, hc1663, hc13, hc7, hc8221, hc32887, hc4111, hc16381, hc8191, hc16447])).elim
  have h31nP : 31 ∉ P := fun h => by have := hM 31 h (by simp); omega
  have h127nP : 127 ∉ P := fun h => by have := hM 127 h (by simp); omega
  exact kill_sharp ctx β h31nP h127nP hβ h4 (by norm_num [β]) (by norm_num [β])

theorem solve_h3_r2_h1 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 4 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h19nP : 19 ∉ P) : False := by
  classical
  obtain ⟨hS1, -, hS3, -, -, hS6, -, -⟩ := facts hP (only_core_257 (e := e)) E
  have hMod3 : ∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p + 1 := fun p hp hp5 hd =>
    hp5 (hS3 3 Nat.prime_three (by decide) (by decide) p hp 5 h5P hd (by decide))
  have ctx : Ctx P a e := ⟨hP, ha, he, E,
    fun c hc h2 hne => hS1 c hc h2 (by simp [hne]),
    fun c hc h2 hne => hS3 c hc h2 (by simp [hne]),
    fun c hc h2 hne => hS6 c hc h2 (by simp [hne]),
    hMod3, prod_lt_two hP E⟩
  by_cases h79P : 79 ∈ P
  · by_cases h631P : 631 ∈ P
    · by_cases h1663P : 1663 ∈ P
      · exact kill_L8b ctx h3P h5P h7P h13P h79P h631P h1663P h19nP
      · exact kill_L8a ctx h3P h5P h7P h13P h79P h631P h19nP h1663P
    · exact kill_L7 ctx h3P h5P h7P h13P h79P h19nP h631P
  · by_cases h103P : 103 ∈ P
    · exact kill_L6 ctx h3P h5P h7P h13P h103P h19nP h79P
    · by_cases h127P : 127 ∈ P
      · exact kill_L5 ctx h3P h5P h7P h13P h127P h19nP h79P h103P
      · exact kill_L4 ctx h3P h5P h7P h13P h19nP h79P h103P h127P

end OMA.Proof257No19No31

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.H1 := by
  refine ⟨23, fun n h hS he32 _ h3 h5 h7 h13 h19 _ => ?_⟩
  by_contra ha24
  have ha : 24 ≤ padicValNat 2 n := by omega
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' hS
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  have he2 : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 257).mpr rfl).2.2
  have he : 4 ≤ n.factorization 257 := by omega
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have memP : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := fun hq hq2 hqz hqd =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, by simp [hqz]⟩
  have h3P := memP Nat.prime_three (by decide) (by decide) h3
  have h5P := memP (by norm_num) (by decide) (by decide) h5
  have h7P := memP (by norm_num) (by decide) (by decide) h7
  have h13P := memP (by norm_num) (by decide) (by decide) h13
  have h19nP : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
    intro hm
    exact h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
  exact OMA.Proof257No19No31.solve_h3_r2_h1 hP ha he E h3P h5P h7P h13P h19nP
