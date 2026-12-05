import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R2
-- Credit: @Cameron-Lyons (adapting the verified branch-and-bound tree of @SlipstreamAI from parent R1.H3)

namespace OMA.P_Erdos1052_z5_e2_R2_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts
  path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
  two_pow_of_no_odd_prime exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem prime_large_20 {m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : 2 ^ 19 ∣ m) (hd : q ∣ 2 ^ m + 1) (hd3 : 3 ∣ q + 1) :
    7340033 ≤ q ∧ 1048576 ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := hm
  have hz : ((2 ^ (2 ^ 19 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 19) k, pow_mul] at hz
  let x : ZMod q := (2 : ZMod q) ^ k
  have hx : x ^ (2 ^ 19 : ℕ) = -1 := by
    change ((2 : ZMod q) ^ k) ^ (2 ^ 19 : ℕ) = -1
    linear_combination hz
  have hn : x ^ (2 ^ 19 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x ^ (2 ^ (19 + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho : orderOf x = 2 ^ 20 := orderOf_eq_prime_pow hn he
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at he
    exact zero_ne_one he
  have hpow : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdvd : 2 ^ 20 ∣ q - 1 := ho ▸ orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < q - 1 := by have := hq.two_le; omega
  have hdvd' : 1048576 ∣ q - 1 := by norm_num at hdvd; exact hdvd
  refine ⟨?_, hdvd'⟩
  by_contra hlt
  obtain ⟨j, hj⟩ := hdvd'
  have hj7 : j < 7 := by omega
  obtain rfl : q = 1048576 * j + 1 := by omega
  interval_cases j
  · omega
  · rcases hq.eq_one_or_self_of_dvd 17 (by norm_num) with h | h <;> omega
  · omega
  · omega
  · rcases hq.eq_one_or_self_of_dvd 5 (by norm_num) with h | h <;> omega
  · omega
  · omega

theorem core25_even_data_19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hmpos : 1 ≤ m) :
    (∀ p ∈ P, 3 ∣ p + 1 → 7340033 ≤ p ∧ 1048576 ∣ p - 1) ∧ (∀ p ∈ P, ¬ 13 ∣ p + 1) := by
  obtain ⟨-, S2, S3, -, -, -, -, S8⟩ := facts hP (hK5 2) E
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 2 ^ 19) hm
    obtain ⟨k, rfl⟩ := h2
    rw [pow_mul]
    have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj => rw [pow_succ, Nat.mul_mod, hj]; norm_num
    have := h4 k
    omega
  obtain ⟨q, hq, hd, hq3⟩ := exists_prime_mod3 _ hmod
  have hn2 : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2m).mp hd
    omega
  have hd3 : 3 ∣ q + 1 := by omega
  have hlarge := prime_large_20 hq hn2 hm hd hd3
  have hqP := S2 q hq hn2 (by simp; omega) hd
  refine ⟨?_, S8 13 (by norm_num) (by norm_num) (by decide) (by norm_num)⟩
  intro p hp hpd
  rw [S3 3 Nat.prime_three (by decide) (by decide) p hp q hqP hpd hd3]
  exact hlarge

theorem ledger5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {T : Finset ℕ} (hT : T ⊆ P) : ¬ 5 ^ 3 ∣ ∏ p ∈ T, (p + 1) := by
  intro h
  have h1 : 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) :=
    h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hT)
  have h2 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_left h1 _
  have h3 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have e : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p = 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [← e]
    exact h2
  have h4 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h4 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h5p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h5p
    exact h5 (this ▸ hp)

-- Part 2: Verified finite branch-and-bound tree (with 19, 79 exhausting 5^2)
-- =============================================================================

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 3 && c != 13 && X.all (fun x => (x + 1) % c != 0))

def has3 (X : List ℕ) : Bool :=
  X.any (fun x => x != 3 && (x + 1) % 3 == 0)

def scanOpens (X : List ℕ) (N : ℕ) : List ℕ :=
  if has3 X || decide (2 * N ≤ 7340033) then opens X else 3 :: opens X

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def candOk (X F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) ||
    (v % 3 == 2 && (has3 X || decide (v < 7340033) || (v - 1) % 1048576 != 0)) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

def winOk (X F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (scanOpens X N)).all (fun d =>
      decide (N < d) || candOk X F N' (2 ^ (Nat.log2 (N / d) + 1) * d - 1))

def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

def jumpOk (X : List ℕ) (N' : ℕ) : Bool :=
  decide (2 ≤ N') && decide (2 * 25 * X.prod * (N' - 1) ≤ 26 * succProd X * N')

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  let k := (opens X).length
  let Q := max N 7340033
  let qnum := if has3 X then 1 else Q + 1
  let qden := if has3 X then 1 else Q - 1
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 26 * succProd X * qnum * (N + 1) ^ (k + 1) <
      2 * 2 ^ 64 * 25 * X.prod * qden * (N - 1) ^ k * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  h3big : ∀ p ∈ P, 3 ∣ p + 1 → 7340033 ≤ p ∧ 1048576 ∣ p - 1
  hno5 : ∀ p ∈ P, p ≠ 19 → p ≠ 79 → ¬ 5 ∣ p + 1
  hm : 64 ≤ m

def St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ 19 ∈ X ∧ 79 ∈ X ∧ ∀ p ∈ P, p < N → p ∈ X

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    by_cases hcd : c ∣ d
    · obtain ⟨e, rfl⟩ := hcd
      have he : e ∣ t.prod := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, mem_subProds t ht e he, rfl⟩)
    · have hcop : Nat.Coprime d c := (hc.coprime_iff_not_dvd.mpr hcd).symm
      have hdt : d ∣ t.prod := hcop.dvd_of_dvd_mul_left hd
      exact List.mem_append_left _ (mem_subProds t ht d hdt)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (hdiv : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hd0 : d ≠ 0 := fun h => hsq 2 Nat.prime_two (h ▸ dvd_zero _)
    by_cases h1 : d = 1
    · rw [h1]; exact one_dvd D
    · have hp : d.minFac.Prime := Nat.minFac_prime h1
      obtain ⟨e, he⟩ := Nat.minFac_dvd d
      set p := d.minFac
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [mul_zero] at he
        exact hd0 he
      have hlt : e < d := by
        have := hp.two_le
        have : 0 < e := Nat.pos_of_ne_zero he0
        nlinarith
      have hed : e ∣ d := ⟨p, by rw [he, mul_comm]⟩
      have hpe : ¬ p ∣ e := fun h => by
        obtain ⟨f, rfl⟩ := h
        exact hsq p hp ⟨f, by rw [he]; ring⟩
      have heD : e ∣ D := ih e hlt
        (fun c hc hcc => hsq c hc (hcc.trans hed))
        (fun c hc hce => hdiv c hc (hce.trans hed))
      have hpD : p ∣ D := hdiv p hp ⟨e, he⟩
      rw [he]
      exact (hp.coprime_iff_not_dvd.mpr hpe).mul_dvd_of_dvd_of_dvd hpD heD

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h3 : c ≠ 3) (h13 : c ≠ 13)
    (hclosed : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  unfold opens
  rw [List.mem_filter]
  refine ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
  exact ⟨⟨h3, h13⟩, fun x hx hmod => hclosed x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hXn : X.Nodup) :
    ∏ p ∈ X.toFinset, (p + 1) = succProd X := by
  rw [List.prod_toFinset _ hXn]
  rfl

theorem prod_eq {X : List ℕ} (hXn : X.Nodup) :
    ∏ p ∈ X.toFinset, p = X.prod := by
  rw [List.prod_toFinset _ hXn]
  simp

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w)
    (h1 : N < t) (h2 : t < 2 * N) : 2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem not_dvd3_of_has3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (h3 : has3 X = true) {p : ℕ} (hp : p ∈ P) (hpX : p ∉ X) :
    ¬ 3 ∣ p + 1 := by
  unfold has3 at h3
  rw [List.any_eq_true] at h3
  obtain ⟨x, hxX, hx⟩ := h3
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx
  intro hd3
  have hx3 : 3 ∣ x + 1 := Nat.dvd_of_mod_eq_zero hx.2
  have eq := C.s3 3 Nat.prime_three (by decide) (by decide) p hp x (hXP x hxX) hd3 hx3
  exact hpX (eq ▸ hxX)

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {N N' : ℕ}
    (h : St P X N) (hchk : winOk X F N N' = true) : St P X N' := by
  obtain ⟨hXP, hXn, h19, h79, hcl⟩ := h
  refine ⟨hXP, hXn, h19, h79, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have hp5 : ¬ 5 ∣ p + 1 := C.hno5 p hp (fun e => hpX (e ▸ h19)) (fun e => hpX (e ▸ h79))
  obtain ⟨i, d, hd2, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  have hdvd : d ∣ p + 1 := ⟨2 ^ i, by rw [hiu]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hd2 (h2 ▸ hcd), fun h5 => hp5 ((h5 ▸ hcd).trans hdvd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ scanOpens X N := fun c hc hcd => by
    obtain ⟨hc2, hc5⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hc5 p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    by_cases hc3 : c = 3
    · subst hc3
      have hno3 : has3 X = false := by
        cases h : has3 X with
        | false => rfl
        | true => exact absurd hcp (not_dvd3_of_has3 C hXP h hp hpX)
      have hbig : 7340033 ≤ p := (C.h3big p hp hcp).1
      unfold scanOpens
      rw [hno3]
      have hlt : ¬ (2 * N ≤ 7340033) := by omega
      simp [hlt]
    · have hco : c ∈ opens X := mem_opens hcX hc3 (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx =>
        hpX ((C.s3 c hc hc2 hc5 p hp x (hXP x hx) hcp hcx) ▸ hx)
      unfold scanOpens
      split_ifs
      · exact hco
      · exact List.mem_cons_of_mem _ hco
  have hscanP : ∀ c ∈ scanOpens X N, c.Prime := fun c hc => by
    unfold scanOpens at hc
    split_ifs at hc
    · exact (C.hP c (hXP c (List.mem_filter.mp hc).1)).1
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Nat.prime_three
      · exact (C.hP c (hXP c (List.mem_filter.mp hc').1)).1
  have hdD : d ∣ (scanOpens X N).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hc5⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hc5 p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (scanOpens X N) := mem_subProds _ hscanP d hdD
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hd2 ⟨(p + 1) / 2, by omega⟩
  have hdN : d ≤ N := by
    by_contra hNd
    have h2 : 2 ^ 1 * d ≤ 2 ^ i * d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hdN)
  · have hwin := pow_window (Nat.pos_of_ne_zero hd0) hdN hiu (by omega) (by omega)
    have hv : 2 ^ (Nat.log2 (N / d) + 1) * d - 1 = p := by rw [hwin]; omega
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, List.any_eq_true] at h1
    rcases h1 with ((h1 | h1) | ⟨hmod3, h3c⟩) | ⟨f, _, ⟨hf1, hfp⟩, hfd⟩
    · omega
    · exact hpX h1
    · have hd3 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ⟨hbig, hdiv21⟩ := C.h3big p hp hd3
      rcases h3c with (hh3 | hlt) | hmod21
      · exact not_dvd3_of_has3 C hXP hh3 hp hpX hd3
      · omega
      · exact hmod21 (Nat.mod_eq_zero_of_dvd hdiv21)
    · have hdvd_f : f ∣ p := Nat.dvd_of_mod_eq_zero hfd
      rcases hpp.eq_one_or_self_of_dvd f hdvd_f with rfl | rfl <;> omega

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem jump_step {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N N' : ℕ}
    (h : St P X N) (hchk : jumpOk X N' = true) : St P X N' := by
  obtain ⟨hXP, hXn, h19, h79, -⟩ := h
  simp only [jumpOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN2, hineq⟩ := hchk
  refine ⟨hXP, hXn, h19, h79, fun p hp hpN' => ?_⟩
  by_contra hpX
  have hF : insert p X.toFinset ⊆ P := Finset.insert_subset hp (fun x hx => hXP x (List.mem_toFinset.mp hx))
  have hpF : p ∉ X.toFinset := fun h => hpX (List.mem_toFinset.mp h)
  have h1 := Finset.prod_sdiff hF (f := fun q => q + 1)
  have h2 := Finset.prod_sdiff hF (f := fun q => q)
  rw [Finset.prod_insert hpF, succProd_eq hXn] at h1
  rw [Finset.prod_insert hpF, prod_eq hXn] at h2
  have hQ : ∏ q ∈ P \ insert p X.toFinset, q ≤ ∏ q ∈ P \ insert p X.toFinset, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have hpos : 0 < ∏ q ∈ P \ insert p X.toFinset, (q + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x
  have hpp : 1 ≤ p := (C.hP p hp).1.pos
  have hstep : 2 * 25 * (p * X.prod) ≤ 26 * ((p + 1) * succProd X) := by
    have hmul : N' * p ≤ (p + 1) * (N' - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, N' = k + 1 := ⟨N' - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : p ≤ k := by omega
      nlinarith
    have h1' : (2 * 25 * X.prod * (N' - 1)) * p ≤ (26 * succProd X * N') * p :=
      Nat.mul_le_mul_right p hineq
    have h2' : (26 * succProd X * N') * p ≤ (26 * succProd X) * ((p + 1) * (N' - 1)) := by
      calc (26 * succProd X * N') * p = (26 * succProd X) * (N' * p) := by ring
        _ ≤ (26 * succProd X) * ((p + 1) * (N' - 1)) := Nat.mul_le_mul_left _ hmul
    have h3' : (2 * 25 * (p * X.prod)) * (N' - 1) ≤ (26 * ((p + 1) * succProd X)) * (N' - 1) := by
      linarith
    exact Nat.le_of_mul_le_mul_right h3' (by omega : 0 < N' - 1)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ q ∈ P \ insert p X.toFinset, q) * (p * X.prod)) <
      (2 ^ m + 1) * 26 * ((∏ q ∈ P \ insert p X.toFinset, (q + 1)) * ((p + 1) * succProd X)) :=
    calc 2 ^ (m + 1) * 25 * ((∏ q ∈ P \ insert p X.toFinset, q) * (p * X.prod))
        = 2 ^ m * ((∏ q ∈ P \ insert p X.toFinset, q) * (2 * 25 * (p * X.prod))) := by ring
      _ ≤ 2 ^ m * ((∏ q ∈ P \ insert p X.toFinset, (q + 1)) * (26 * ((p + 1) * succProd X))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hstep)
      _ < (2 ^ m + 1) * ((∏ q ∈ P \ insert p X.toFinset, (q + 1)) * (26 * ((p + 1) * succProd X))) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
            (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.succ_pos p) hSpos)))
      _ = (2 ^ m + 1) * 26 * ((∏ q ∈ P \ insert p X.toFinset, (q + 1)) * ((p + 1) * succProd X)) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E qnum qden : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi) (hqden : 0 < qden)
    (h : (2 ^ 64 + 1) * 26 * S * qnum * (N + 1) ^ (E + 1) <
      2 * 2 ^ 64 * 25 * Pi * qden * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * ((qnum : ℚ) / qden) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hqdq : (0 : ℚ) < qden := by exact_mod_cast hqden
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * ((qnum : ℚ) / qden) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * qnum * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * qden * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, h19, h79, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (P.filter (fun p => p ∉ X)).card (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hRX : ∀ q ∈ R, q ∉ X := fun q hq => hQX q (hRQ q hq)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  let Q := max N 7340033
  let qnum : ℕ := if has3 X then 1 else Q + 1
  let qden : ℕ := if has3 X then 1 else Q - 1
  have hqden_pos : 0 < qden := by
    dsimp [qden, Q]
    split_ifs <;> omega
  have hq1 : (1 : ℚ) ≤ (qnum : ℚ) / (qden : ℚ) := by
    dsimp [qnum, qden, Q]
    split_ifs
    · norm_num
    · have hQ2 : (2 : ℚ) ≤ (max N 7340033 : ℕ) := by exact_mod_cast (by omega : 2 ≤ max N 7340033)
      have he : ((max N 7340033 - 1 : ℕ) : ℚ) = (max N 7340033 : ℕ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ max N 7340033)]; norm_num
      rw [Nat.cast_add, Nat.cast_one, he, le_div_iff₀ (by linarith)]
      linarith
  -- Part A: g q = 3
  have hprod3 : ∏ q ∈ R.filter (fun q => g q = 3), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (qnum : ℚ) / (qden : ℚ) := by
    rcases Finset.eq_empty_or_nonempty (R.filter (fun q => g q = 3)) with hempty | ⟨q0, hq0⟩
    · rw [hempty, Finset.prod_empty]
      exact hq1
    · obtain ⟨hq0R, hg0⟩ := Finset.mem_filter.mp hq0
      have hd3 : 3 ∣ q0 + 1 := hg0 ▸ (hg q0).1
      have hsing : R.filter (fun q => g q = 3) = {q0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hq0, fun q hq => by
          obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq
          exact C.s3 3 Nat.prime_three (by decide) (by decide) q (hRP q hqR) q0 (hRP q0 hq0R)
            (hgq ▸ (hg q).1) hd3⟩
      rw [hsing, Finset.prod_singleton]
      have hno3 : has3 X = false := by
        cases h3 : has3 X with
        | false => rfl
        | true => exact absurd hd3 (not_dvd3_of_has3 C hXP h3 (hRP q0 hq0R) (hRX q0 hq0R))
      have hq0Q : Q ≤ q0 := max_le (hQN q0 (hRQ q0 hq0R)) (C.h3big q0 (hRP q0 hq0R) hd3).1
      have hB := B_anti (by omega : 2 ≤ Q) hq0Q
      dsimp [qnum, qden]
      rw [hno3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have he : ((Q - 1 : ℕ) : ℚ) = (Q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Q)]; norm_num
      rw [Nat.cast_add, Nat.cast_one, he]
      exact hB
  -- Part B: g q ≠ 3 ∧ g q ≠ 1 (maps injectively into opens X)
  let Rrest := R.filter (fun q => ¬ g q = 3)
  have hA : ∀ q ∈ Rrest, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    obtain ⟨hqR, hne3⟩ := Finset.mem_filter.mp hq
    have hqP := hRP q hqR
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hqR (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hne3 (fun e => C.hc13 q hqP (e ▸ (hg q).1)) fun x hx hcx => ?_
    exact hRX q hqR ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hcardA : (Rrest.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q (Finset.mem_filter.mp hqR).1) h1
      exact C.s3 _ hc hc2 hcz q (hRP q (Finset.mem_filter.mp hqR).1)
        q' (hRP q' (Finset.mem_filter.mp hqR').1) (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ Rrest.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  -- Part C: g q = 1 (pure Mersenne primes since 5 is exhausted!)
  have hpow : ∀ q ∈ Rrest.filter (fun q => ¬ g q ≠ 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hg1'⟩ := Finset.mem_filter.mp hq
    have hqR := (Finset.mem_filter.mp hq1).1
    have hqno5 : ¬ 5 ∣ q + 1 := C.hno5 q (hRP q hqR) (fun e => hRX q hqR (e ▸ h19))
      (fun e => hRX q hqR (e ▸ h79))
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hqno5 (this ▸ hcd)
  have hprodC : ∏ q ∈ Rrest.filter (fun q => ¬ g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q = 3)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not Rrest (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hRrest : ∏ q ∈ Rrest, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit2]
    exact mul_le_mul hprodA hprodC
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (pow_nonneg hB0 _)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((qnum : ℚ) / (qden : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, mul_assoc]
    exact mul_le_mul hprod3 hRrest
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (le_trans zero_le_one hq1)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hpow64 : (1 : ℚ) + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    have : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) C.hm
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) this]
  have hX0 : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := by positivity
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have htot : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((qnum : ℚ) / (qden : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    calc (2 : ℚ)
        = (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := (balance_q C).symm
      _ = (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
            (((succProd X : ℚ) / (X.prod : ℚ)) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) := by
          rw [hsplitP]
      _ ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) *
            (((succProd X : ℚ) / (X.prod : ℚ)) *
              (((qnum : ℚ) / (qden : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
                (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hpow64 (by norm_num)
          · exact mul_le_mul_of_nonneg_left (hpath.trans hRbound) hX0
          · exact mul_nonneg hX0 hP0
          · positivity
      _ = _ := by ring
  have hlt := final_ineq hN5 (List.prod_pos hXpos) hqden_pos hnum
  linarith

inductive T where
  | U : T
  | L : T
  | J : ℕ → T → T
  | W : ℕ → List ℕ → T → T
  | B : T → T → T

def chk : T → List ℕ → ℕ → Bool
  | .U, X, _ => upOk X
  | .L, X, N => lowOk X N
  | .J N' t, X, _ => jumpOk X N' && chk t X N'
  | .W N' F t, X, N => winOk X F N N' && chk t X N'
  | .B t1 t2, X, N => !decide (N ∈ X) && chk t1 (N :: X) (N + 1) && chk t2 X (N + 1)

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X : List ℕ) (N : ℕ), chk t X N = true → St P X N → False
  | .U, _, _, hchk, h => up_kill C h hchk
  | .L, _, _, hchk, h => low_kill C h hchk
  | .J N' t, X, _, hchk, h => by
    simp only [chk, Bool.and_eq_true] at hchk
    exact sound C t X N' hchk.2 (jump_step C h hchk.1)
  | .W N' F t, X, N, hchk, h => by
    simp only [chk, Bool.and_eq_true] at hchk
    exact sound C t X N' hchk.2 (extend C h hchk.1)
  | .B t1 t2, X, N, hchk, h => by
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    obtain ⟨⟨hNX, h1⟩, h2⟩ := hchk
    obtain ⟨hXP, hXn, h19, h79, hcl⟩ := h
    by_cases hNP : N ∈ P
    · refine sound C t1 (N :: X) (N + 1) h1 ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hNX, hXn⟩,
        List.mem_cons_of_mem _ h19, List.mem_cons_of_mem _ h79, fun p hp hpN => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hNP
        · exact hXP x hx
      · by_cases hpeq : p = N
        · rw [hpeq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcl p hp (by omega))
    · refine sound C t2 X (N + 1) h2 ⟨hXP, hXn, h19, h79, fun p hp hpN => ?_⟩
      have hne : p ≠ N := fun e => hNP (e ▸ hp)
      exact hcl p hp (by omega)

def tree : T :=
  let laa := [3, 5, 7];let lab := [3, 5];let lac := [3, 7];let lad := [3, 5, 7, 13];let laf := [3, 5, 47];let lag := [3, 5, 7, 47];let lah := [3, 5, 31];let lai := [3, 5, 7, 71];let laj := [3, 7, 47];let lak := [3, 5, 7, 233];let lal := [3, 47];let lam := [3, 5, 7, 31];let lan := [3, 5, 11, 47];let lao := [3, 11, 47];let lap := [3, 7, 11];let laq := [3, 5, 7, 11];let lar := [3, 5, 71, 1531];let las := [3, 5, 19];let lat := [3, 7, 13];let lau := [3, 211];let lav := [3, 5, 11, 31];let law := [3, 5, 13, 17];let lax := [3, 5, 211];let lay := [3, 5, 17];let laz := [3, 5, 23];let lba := [3, 7, 41];let lbb := [3, 5, 7, 41];let lbc := [3, 5, 1531];let lbd := [3, 5, 7, 19];let lbe := [3, 5, 13];let lbf := [3, 5, 7, 131, 167];let lbg := [3, 7, 13, 47, 113];let lbh := [3, 5, 233];let lbi := [3, 5, 7, 11, 47];let lbj := [3, 17];let lbk := [3, 5, 31, 47, 61];let lbl := [3, 7, 11, 37, 47];let lbm := [3, 7, 11, 47];let lbn := [5, 7];let lbo := [3, 5, 11];let lbp := [3, 5, 41];let lbq := [3, 11];let lbr := [3, 5, 31, 47];let lbs := [3, 5, 7, 137];let lbt := [3, 5, 11, 13, 17, 47];let lbu := [3, 5, 11, 37, 47];let lbv := [3, 5, 7, 1531];let lbw := [3, 13, 17];let lbx := [3, 5, 2357];let lby := [3, 5, 211, 233];let lbz := [3, 5, 14923];let lca := [3, 7, 11, 47, 113, 1447];let lcb := [3, 7, 13, 17];let lcc := [3, 13];let lcd := [3, 5, 1259, 2357];let lce := [3, 5, 13, 113];let lcf := [3, 7, 47, 137];let lcg := [3, 5, 137];let lch := [3, 31];let lci := [3, 5, 11, 17, 47];let lcj := [3, 5, 1447];let lck := [3, 5, 7, 47, 137];let lcl := [3, 5, 11, 13];let lcm := [3, 5, 17, 31];let lcn := [3, 5, 31, 61];let lco := [3, 7, 11, 13];let lcp := [3, 13, 17, 179];let lcq := [3, 5, 7, 13, 19];let lcr := [3, 5, 7, 29, 31];let lcs := [3, 5, 7, 37, 47];let lct := [3, 5, 7, 11, 37, 47];let lcu := [3, 7, 71];let lcv := [3, 11, 31, 47];let lcw := [3, 23];let lcx := [3, 5, 47, 223, 619, 88093];let lcy := [3, 5, 7, 1447];let lcz := [3, 5, 7, 17];let lda := [3, 5, 7, 23];let ldb := [3, 5, 7, 3701];let ldc := [5, 41];let ldd := [3, 5, 19, 29, 233];let lde := [3, 5, 7, 233, 307];let ldf := [3, 5, 7, 71, 1447];let ldg := [3, 7, 11, 47, 113];let ldh := [3, 7, 37, 47, 137];let ldi := [3, 5, 7, 11, 17, 89, 1171];let ldj := [3, 5, 7, 31, 4937, 33773];let ldk := [3, 5, 113, 1447];let ldl := [3, 5, 7, 11, 233];let ldm := [3, 5, 7, 113];let ldn := [3, 5, 7, 13, 283];let ldo := [3, 5, 71];let ldp := [3, 7, 13, 47, 113, 1447];let ldq := [3, 7, 19];let ldr := [3, 11, 13];let lds := [3, 29, 31];let ldt := [3, 7, 233];let ldu := [3, 5, 19, 9241, 33601];let ldv := [3, 5, 31, 4937, 33773];let ldw := [3, 5, 37, 2357];let ldx := [3, 5, 7, 11, 31];let ldy := [3, 5, 7, 13, 31];let ldz := [3, 11, 47, 113, 1447];let lea := [3, 13, 211];let leb := [3, 5, 1259];let lec := [3, 5, 19, 419, 33601];let led := [3, 5, 7, 13, 229, 283];let lee := [3, 5, 7, 23, 131, 167];let lef := [3, 5, 7, 29];let leg := [3, 5, 7, 97];let leh := [3, 5, 71, 223, 88093];let lei := [3, 7, 1447];let lej := [3, 113, 1447];let lek := [3, 1259];let lel := [3, 5, 11, 17, 29, 31];let lem := [3, 5, 11, 349];let len := [3, 5, 13, 211];let leo := [3, 5, 19, 109];let lep := [3, 5, 7, 37, 47, 137];let leq := [3, 5, 71, 113, 1531];let ler := [3, 5, 71, 113];let les := [3, 7, 11, 113];let leu := [3, 11, 19];let lev := [3, 11, 31];let lew := [3, 19];let lfe := [3, 5, 29, 31];let lff := [3, 5, 37, 79];let lfg := [3, 5, 7, 139];let lfh := [3, 5, 7, 181];let lfi := [3, 7, 37, 47];let lfs := [3, 1571];let lft := [3, 47, 137];let lgh := [3, 71];let lgi := [3, 79];let maa := 4194271;let mab := 8388543;let mac := 2562927;let mad := 16777183;let mae := 9623295;let maf := 33554167;let mag := 134216703;let mah := 67108335;let mai := 1281463;let maj := 1048573;let mak := 33554367;let mal := 524287;let mam := 2562943;let man := 67108351;let mao := 2096893;let map := 4193787;let maq := 1048575;let mar := 2147483647;let mas := 4811581;let mat := 312038415;let mau := 4811647;let mav := 4294967295;let maw := 153970575;let max := 164036607;let may := 41007103;let maz := 82014207;let mba := 1048447;let mbb := 19246589;let mbc := 1073733615;let mbd := 1153183;let mbe := 9623163;let mbf := 9623161;let mbg := 18450687;let mbh := 5125887;let mbi := 19246323;let mbj := 19502401;let mbk := 2097147;let mbl := 2405791;let mbm := 9623167;let mbn := 2306367;let mbo := 131071;let mbp := 19246335;let mbq := 134216669;let mbr := 9225343;let mbs := 16777085;let mbt := 262111;let mbu := 1994623;let mbv := 268433405;let mbw := 39004803;let mbx := 156019207;let mby := 82018303;let mbz := 524221;let mca := 153970591;let mcb := 307941149;let mcc := 3989247;let mcd := 76985287;let mce := 328054527;let mcf := 328073213;let mcg := 524223;let mch := 536866807;let mci := 4811583;let mcj := 19246325;let mck := 67108733;let mcl := 5085841;let mcm := 8169495127;let mcn := 624076829;let mco := 33292033;let mcp := 160183;let mcq := 164028413;let mcr := 307941183;let mcs := 656109053;let mct := 9623165;let mcu := 66584067;let mcv := 137437872127;let mcw := 164027263;let mcx := 2147467229;let mcy := 2147477503;let mcz := 33548287;let mda := 38493177;let mdb := 16338990255;let mdc := 1531;let mdd := 325493823;let mde := 38492669;let mdf := 1073733343;let mdg := 2097149;let mdh := 261455619871;let mdi := 262143;let mdj := 9622527;let mdk := 10172191;let mdl := 20344383;let mdm := 36901373;let mdn := 37587;let mdo := 134217465;let mdp := 536866809;let mdq := 615882297;let mdr := 1180843903;let mds := 1301975287;let mdt := 1312218105;let mdu := 5248876543;let mdv := 1571;let mdw := 2405487;let mdx := 33601;let mdy := 5125853;let mdz := 67096575;let mea := 164016583;let meb := 268433337;let mec := 292908735;let med := 307945471;let mee := 320367;let mef := 650987645;let meg := 656146423;let meh := 19708239871;let mei := 37591;let mej := 39411668161;let mek := 78823336321;let mel := 78823336323;let meo := 1231764607;let mep := 1231764727;let meq := 185221;let mer := 370441;let mes := 38492645;let met := 40686727;let meu := 75183;let mev := 80127;
  (  (.J 11 (.W 21 [3] (.W 31 [] (.B (.W 37 [] (.B (.W 61 [] (.B (.W 73 [3] (.B (.J 155 (.W 157 [] (.B (.J
  9940 (.W 19879 [3, 107] (.W 22921 [5] (.B (.W 31231 [] (.B (.J 40062 (.W 45841 [] (.B (.J 317746 (.W
  366727 [] (.B (.J 2378990 (.W 4757979 laa (.W 9515957 lal (.W 19031913 [3, 11, 1567] (.W
  38063825 lch .L))))) (.W mal [3] (.B (.J 806571 (.W maj [97] (.B (.J 3494795 (.W 5867647
  lac (.B (.J 8642014 (.W 17284027 leu (.W 34568053 lah (.W 69136105 las (.W
  138272209 lat .L))))) (.W 11735295 laj (.W 23470589 lbq (.W 46941177 lcm
  .L)))))) (.W 1466911 [3] (.B (.J 1791755 (.W 3583509 lap (.W 7167017 laa (.W 14334033
  [3, 17, 47] (.W mad [11] (.B (.W mak lab .L) (.W mak [3] .L))))))) (.W 2933823 lac
  (.W 5867645 laa (.W 5867647 [] (.B (.W 11735295 [3, 19, 47] .L) (.W 11735295 lal .L))))))))))
  (.W maq [3, 97] (.W 1466911 [3] (.B (.W 2933823 lap (.W 5867645 lac .L)) (.W 2933823
  lac (.W 5867645 lac .L)))))))))) (.W 91683 lac (.W mbo [3] (.B (.W mdi [3, 11, 13, 29]
  (.W 524285 [3] (.W mal [] (.B (.W maj [13, 83, 97] .L) (.W maq [3, 13, 83, 97] .L))))) (.W
  mdi [3, 13, 29] (.W 524285 [3] .L)))))))) (.W 45841 [7] (.B (.W 91683 lbj (.W mbo [11] (.B
  (.W mdi lbq (.W 366727 [3] (.B (.W 499711 [] .L) (.W 499711 [] .L)))) (.W mdi [3] .L)))) (.W
  91683 [3] (.W mbo lbq (.B (.W mdi [3, 11, 29] .L) (.W mdi [3, 29] .L)))))))) (.W 31231 []
  (.B (.W 62463 laa (.W 124925 [3, 31, 277] (.W mbo [] (.B (.W 149503 [] (.B (.W 299007
  lcl .L) (.W 299007 ldr .L))) (.W 149503 [] .L))))) (.W 62463 laa (.W 124925
  [3, 5, 31, 277] .L)))))))) (.W 315 [3] (.W 487 [3] (.B (.W 631 [7, 11] (.B (.W 1263 lat (.W 2525
  laz (.W 5049 laa .L))) (.W 1263 lac (.W 2525 laz .L)))) (.W 631 [7, 11] (.B (.W
  1263 lcc (.W 1951 [] (.B (.W 3903 [3, 5, 23, 47] .L) (.W 3903 laz .L)))) (.W 1263 [3] (.W
  1951 [3] .L)))))))))) (.W 127 [11] (.B (.W 157 [3] (.B (.J 171 (.W 313 lbo (.B (.J 374 (.W 487
  [] (.B (.J 1608 (.W 2503 lcw (.B (.J 4493 (.W 8191 lab (.B (.J 9952 (.W 15583 [3] (.B (.J 27537
  (.W mei laa (.B (.J 102952 (.W mbo lac (.B (.J 479878 (.W mal lab (.B (.J 5665264
  (.W 11330527 laf (.W mad [3, 71, mdc] (.B (.W mak lfg (.W man
  lav (.B (.W mby [3, 7, 163] (.B (.W max [3, 5, 7, 19, 31] (.W med laa
  .L)) (.W mea [3, 5, 7, 19, 31] (.B (.W med [3] .L) (.W med laa .L))))) (.W
  mby [3, 7, 163] (.B (.W max lbd (.W med laq .L)) (.W mea
  lbd .L)))))) (.W mak lfg (.W man lav (.B (.W mby
  [3, 5, 7, 163] (.B (.W max lam .L) (.W mea lam .L))) (.W mby
  [3, 5, 7, 163] (.B (.W max laa .L) (.W mea laa .L)))))))))) (.W mba [3] (.B
  (.W mbu len (.B (.W mao [] (.B (.J 6586320 (.W 13172639 lal (.W 26345277
  lai (.W 52690553 lch (.W man [5] (.B (.W mby [3, 163] (.B (.W max
  lam .L) (.W max [3, 7, 31] .L))) (.W mby [3, 163] (.B (.W max laa .L)
  (.W max lac .L))))))))) (.W map laa (.W maa [3] (.B (.W mau [3] (.B (.J
  5480162 (.W 10960323 lcs (.W 21920645 laa (.W maf [3, 29] (.B (.W mah
  lcm (.W mby [3] (.B (.W max ldb .L) (.W max ldb
  .L)))) (.W mah lah (.W mby [3] (.B (.W max [3, 5, 7, 229, 3701] .L) (.W
  max [3, 5, 7, 229, 3701] .L))))))))) (.W mae lbi (.W mbb lac (.W
  maf lef (.B (.W mah lcm .L) (.W mah lah .L))))))) (.W
  mau [3] (.B (.W mae lbu (.W mbb lcu (.W mda lfe
  .L))) (.W mae lan (.W mbb lcu (.W mda lcr .L))))))))))
  (.W mao [] (.B (.W map laa (.W maa [] (.B (.W mau [3] (.B (.J 4832595 (.W 9665189
  lct (.W 19330377 lac (.W maf [3, 5, 139] (.B (.W mah lcm (.W
  mby lac (.B (.W max ldb .L) (.W max ldb .L)))) (.W mah
  lah (.W mby lac .L))))))) (.W mae lbi (.W mbb lac (.W maf
  lfg (.B (.W mah lcm .L) (.W mah lah .L))))))) (.W mau [3]
  (.B (.W mae lbu (.W mbb lcu (.W mda [3, 5, 31, 139] .L))) (.W
  mae lan (.W mbb lcu (.W mda [3, 5, 7, 31, 139] .L)))))))) (.W map
  lac (.W maa [3] (.B (.W mau [3] (.B (.W mae [5, 7, 11, 37, 47] (.W mbb [3] (.W
  maf [5, 29, 139] .L))) (.W mae lbi (.W mbb [3] .L)))) (.W mau [3] (.B
  (.W mae lbu (.W mbb lgh .L)) (.W mae lan (.W mbb
  lgh .L))))))))))) (.W mbu len (.B (.W mcc laa (.W maa [7] (.B (.W
  mau [3] (.B (.W mae lbl (.W mbb [3, 7, mdc] .L)) (.W mae
  lbm (.W mbb [3, 7, mdc] .L)))) (.W mau [3] (.B (.W mae [3, 11, 37, 47] (.W
  mbb [3, 7, 71, mdc] .L)) (.W mae lao (.W mbb [3, 7, 71, mdc] .L))))))) (.W
  mcc lac (.W maa lac (.B (.W mau [3] (.B (.W mae lct (.W
  mbb [3, mdc] .L)) (.W mae lbi .L))) (.W mau [3] (.B (.W mae
  lbu .L) (.W mae lan .L))))))))))))) (.W mbt [3] (.B (.W mbz
  laa (.B (.W mal [] (.B (.W maj lbj (.B (.W mbu lax (.B (.W mcc
  laa (.W mau [3, 41] (.B (.W mae lbl (.W mbb lei (.W mda
  lah .L))) (.W mae lbm (.W mbb lei (.W mda lam
  .L)))))) (.W mcc laa (.W mau [3, 41] (.B (.W mae lct (.W mbb
  [3, 1447] .L)) (.W mae lbi (.W mbb [3, 1447] .L))))))) (.W mbu lax
  (.B (.W mcc laa (.W mau lbp (.B (.W mae [3, 11, 37, 47] (.W mad
  lei .L)) (.W mae lao (.W mad lei .L))))) (.W mcc lac (.W
  mau lbp (.B (.W mae lbu .L) (.W mae lan .L)))))))) (.W
  maq lbj (.W mbu lax (.B (.W mcc laa (.W mau [3, 41] .L)) (.W mcc
  lac .L)))))) (.W mal [] (.B (.W maj [3] (.B (.W mbu lax (.B (.W mcc
  lad (.W mau [3] (.B (.W mae [3, 7, 11, 37, 47, 137] .L) (.W mae
  [3, 7, 11, 47, 137] .L)))) (.W mcc lad (.W mau [3] (.B (.W mae
  [5, 7, 11, 37, 47, 137] .L) (.W mae [3, 5, 7, 11, 47, 137] .L)))))) (.W mbu lax (.B (.W
  mcc lad (.W mau lab .L)) (.W mcc lat (.W mau lab .L)))))) (.W
  maq [3] (.W mbu lax (.B (.W mcc lad .L) (.W mcc lat .L))))))))
  (.W mcg laa (.W mal [3] (.B (.W mba [3] (.B (.W maj [] (.B (.W mbu lax
  (.B (.W mao [] (.B (.W map laa .L) (.W map laa .L))) (.W mao [] (.B (.W
  map laa .L) (.W map laa .L))))) (.W mbu lax (.B (.W mao [] (.B (.W
  map laa .L) (.W map laa .L))) (.W mao [] (.B (.W map laa .L) (.W
  map lac .L))))))) (.W maj [] (.B (.W mbu lax (.B (.W mcc laa .L) (.W
  mcc laa .L))) (.W mbu lax (.B (.W mcc laa .L) (.W mcc lac
  .L))))))) (.W mba [3] (.B (.W mbu lax .L) (.W mbu lax .L))))))))))) (.W
  meu lac (.W mbo laa (.B (.W meq lac (.B (.W mbt lab (.B (.W mer lbq
  (.B (.W mbz lab (.B (.W mal [3] (.B (.W maj lcp (.B (.W mbu [3] .L) (.W
  mbu [3] .L))) (.W maq lcp .L))) (.W mal [3] (.B (.W maj lcp
  (.B (.W mbu [3] .L) (.W mbu [3] .L))) (.W maq lcp .L))))) (.W mbz lab
  (.B (.W mal [3] (.B (.W maj lbw (.B (.W mbu lac .L) (.W mbu lac .L))) (.W
  maq lbw .L))) (.W mal [3] (.B (.W maj lbw .L) (.W maq lbw
  .L))))))) (.W mer lbq (.B (.W mal lab (.B (.W mba [3, 17, 179] .L) (.W mba
  [3, 17, 179] .L))) (.W mal lab (.B (.W mba lbj .L) (.W mba lbj .L))))))) (.W
  mbt lab (.B (.W mbz lbi (.B (.W mal [3] (.B (.W maj lcb .L)
  (.W maq lcb .L))) (.W mal [3] (.B (.W maj lcb .L) (.W maq
  lcb .L))))) (.W mcg lbi (.W mal [3] (.B (.W mba [3, 7, 11, 13, 17]
  .L) (.W mba [3, 7, 11, 13, 17] .L)))))))) (.W meq lac (.B (.W mbt lab (.B (.W mer
  [3] (.B (.W mbz lab .L) (.W mbz lab .L))) (.W mer [3] (.B (.W mal lab .L) (.W
  mal lab .L))))) (.W mbt lab (.B (.W mbz lag .L) (.W mcg lag
  .L))))))))))) (.W 16381 [5] (.B (.J 25354 (.W 36037 [3, 7, 181] (.B (.J 85528 (.W mbo lac (.B (.J
  246141 (.W 492281 laq (.W mal lew (.B (.W maj lcb (.B (.W mbd [3]
  (.B (.J 2989318 (.W maa [3, 5, 113] (.B (.J 10405388 (.W 20810775 [3, 5, 113] (.W mcz [3] (.B
  (.W maf [] (.B (.W mah [3, 5, 7, 17, 31, 397] (.W mby [3] (.B (.W max
  ldn (.W mcf lbf (.W meg lbh (.B (.W mdf
  [5, 7, 1483] .L) (.W mdf [5, 7, 1483] .L))))) (.W max [3, 7, 13, 283, 3539] (.W mcf
  lbf (.W 656146425 [3, 5, 17, 233] .L)))))) (.W mah [3, 5, 7, 31, 397] (.W mby
  [3] (.B (.W max led (.W mcf lbf (.W meg
  lak .L))) (.W max [3, 7, 13, 229, 283, 3539] (.W mcf lbf
  .L))))))) (.W maf [] (.B (.W 66572383 lam (.B (.W mby lbj (.B (.W max
  ldn (.W mcf lab (.W meg [3, 5, 19, 233] .L))) (.W max
  ldn (.W mcf lab .L)))) (.W mby lay (.B (.W max
  [3, 5, 7, 13, 283, 1381] (.W mcf lbf (.W meg lak .L))) (.W
  max [3, 7, 13, 283, 1381, 3539] (.W mcf lee .L)))))) (.W 66572383
  lam (.B (.W mby [3] (.B (.W max [5, 7, 13, 229, 283] (.W mcf [3] .L)) (.W
  max led (.W mcf [3] .L)))) (.W mby lab (.B (.W max
  [3, 5, 7, 13, 229, 283, 1381] (.W mcf lbf .L)) (.W max
  [3, 7, 13, 229, 283, 1381, 3539] (.W mcf lee .L)))))))))))) (.W mab
  lap (.W mdk [3, 7, 13, 47] (.B (.W mdl [3, 71, 151] (.W mcz [] (.B (.W mdz
  [3, 5, 31, 397] (.W man [] (.B (.W mag [3, 7, 31] .L) (.W mag lac .L)))) (.W
  mdz lah (.W man [3] (.B (.W mag [3, 7, 31, 1381] .L) (.W mag [3, 7, 1381]
  .L))))))) (.W mdl ler (.W mco lab (.B (.W mcz [] (.B (.W mdz
  [3, 5, 31, 397] .L) (.W mdz lah .L))) (.W mcz [3] (.B (.W mdz [3, 5, 7, 31, 397]
  .L) (.W 66572383 lam .L)))))))))))) (.W mbn lak (.W maa lce
  (.B (.W mab laq (.W mdk lbm (.B (.W mdl [3, 7, 151] .L) (.W mdl
  ldm .L)))) (.W mab laq (.W mdk lbm (.B (.W mdl
  [3, 7, 71, 151] .L) (.W mdl [3, 5, 7, 71, 113] .L))))))))) (.W mbd [3] (.B (.W mbn
  lak (.W maa lce (.B (.W mab laq (.W mdk [3, 13, 47] (.B
  (.W mad [3] (.B (.W mcz [3, 151] .L) (.W mcz [3, 151] .L))) (.W mad [3, 5, 113] (.B
  (.W mcz lab .L) (.W mcz lab .L)))))) (.W mab laq (.W mdk [3, 13, 47]
  (.B (.W mad lgh .L) (.W mad ler .L))))))) (.W mbn lak (.W
  maa lce (.B (.W mab laq (.W mdk lao .L)) (.W mab
  laq .L)))))))) (.W maq lcb (.W mbd [3] (.B (.W mbn lak (.W
  maa lce (.B (.W mab lap .L) (.W mab lap .L)))) (.W mbn
  lak (.W maa lce .L))))))))) (.W mdi lab (.W 524285 lbd (.W
  mal [] (.B (.W maj [3, 7, 17] (.B (.W mbd [3] (.B (.W mbn lak .L) (.W mbn
  lak .L))) (.W mbd [3] (.B (.W mbn lak .L) (.W mbn lak
  .L))))) (.W maq [3, 7, 17] (.W mbd [3] .L))))))))) (.W mei [] (.B (.J 77886 (.W mbo
  laa (.B (.J 191945 (.W 383889 [3, 7, 11, 23] (.W mal lew (.B (.W maj lbe (.B
  (.W mbk lby (.W maa [3, 7, 139] (.B (.W mau [3] (.B (.W mae
  lbl .L) (.W mae lbm .L))) (.W mau [3] (.B (.W mae
  lbl .L) (.W mae lbm .L)))))) (.W mbk lby (.W maa
  [3, 7, 139] (.B (.W mau lab (.B (.W mae lbl .L) (.W mae lbm
  .L))) (.W mau lab (.B (.W mae lbl .L) (.W mae lbm .L))))))))
  (.W maq lbe (.W mdg lby (.W maa [3, 7, 139] .L))))))) (.W mdi
  lcw (.W 524285 ldq (.W mal [] (.B (.W maj lab (.B (.W mbk lby .L)
  (.W mbk lby .L))) (.W maq lab .L)))))))) (.W meu laa (.W mbo
  laa (.B (.W meq lac (.B (.W mer [3, 5, 11, 23] (.B (.W mal leu (.B (.W
  maj [3, 5, 13, 17, 179] .L) (.W maq [3, 5, 13, 17, 179] .L))) (.W mal leu (.B (.W
  maj law .L) (.W maq law .L))))) (.W 370443 [3, 5, 7, 11, 23, 47] (.W
  mal leu .L)))) (.W meq lac (.B (.W mer laz .L) (.W 370443 [3, 5, 7, 23, 47]
  .L))))))))))) (.W 20023 lew (.B (.W 36037 lac (.B (.J 43869 (.W 72073 lac (.B (.J 112101 (.W
  mbo [3] (.B (.J 774508 (.W mba [17] (.B (.J 2964264 (.W maa lab (.B (.J 10108011 (.W
  20216021 [3, 5, 11, 113] (.W maf [3, 11, 29] (.B (.W may lah (.B (.W maz
  lcz (.W mcq [3, 5, 7, 173] (.W 292904671 lbb (.B (.W 585809343
  [3, 7, 13, 233, 307] .L) (.W 585809343 [3, 7, 233, 307] .L))))) (.W maz [3, 5, 7, 17, 23] (.W
  mcq [3, 5, 7, 173] (.W 292904671 lbb .L))))) (.W may lah (.B (.W maz
  laa (.W mcq [3, 5, 7, 173, 229] (.W 292904671 lba .L))) (.W maz lda
  (.W mcq [3, 5, 7, 173, 229] .L)))))))) (.W mcl [3] (.B (.J 7105929 (.W mbr laf (.B
  (.J 30930535 (.W met lds (.B (.J 128991119 (.W 257982237 laa (.W 515964473
  lbo (.W 1031928945 ldt (.W mdr [3, 8941] (.B (.W mar [3, 5, 53] .L) (.W
  mar [3, 5, 53] .L))))))) (.W man [3] (.B (.W mag lam (.W 162746911 lac
  (.B (.W mdd [3, 5, 281] (.W mch [7] (.B (.W mbc [3, 29, 233] (.W mdr [3] (.B
  (.W mds [] (.B (.W mar lab .L) (.W mar lab .L))) (.W mds [] (.B (.W
  mar lab .L) (.W mar lab .L)))))) (.W mbc [3, 233] (.W mdr [3] (.B (.W
  mds [] (.B (.W mar lbn .L) (.W mar lbn .L))) (.W mds [] .L))))))) (.W
  mdd lab (.W mch lac (.B (.W mbc [3, 17, 29, 233] .L) (.W mbc
  [3, 17, 233] .L))))))) (.W mag laa (.W 162746911 lac (.B (.W mdd [3, 5, 11, 281]
  (.W mef ldt .L)) (.W mdd lbo (.W mef ldt .L)))))))))) (.W
  mbg [3, 13, 71] (.W mdm lds (.W met [5] (.B (.W man [3] (.B (.W mag
  lam (.W mbv [3, 7, 173] .L)) (.W mag laa .L))) (.W man [3] (.B (.W
  mag lah .L) (.W mag lab .L)))))))))) (.W mbr laf (.B (.W mbg
  ler (.W mco lbq (.B (.W may lds (.B (.W maz laa .L) (.W
  maz laa .L))) (.W may lds (.B (.W man lab (.B (.W mag
  lam .L) (.W mag laa .L))) (.W man lab (.B (.W mag [3, 5, 7, 23, 31]
  .L) (.W mag lda .L)))))))) (.W mbg [3, 5, 11, 71, 113] (.W mco lbq (.B
  (.W may [5, 29, 31] (.B (.W maz lab .L) (.W maz lab .L))) (.W may
  lfe (.B (.W man lab .L) (.W man lab .L))))))))))))) (.W 2096895 [3, 13, 71]
  (.W mam laa (.B (.W maa laa (.B (.W mab laa (.W mbr [47] (.B (.W
  mbg [3, 5, 113, mdc] (.W maf [3, 887, 2357] .L)) (.W mbg [3, 11, 113, mdc] (.W
  maf [3, 887, 2357] .L))))) (.W mab lab (.W mbr lal (.B (.W mbg
  leq (.W mco [887, 2357] .L)) (.W mbg [3, 11, 71, 113, mdc] .L)))))) (.W
  maa laa (.B (.W mcl [3] (.B (.W mbr laj (.B (.W mbg [3, 5, 13, mdc] (.W
  maf [3] .L)) (.W mbg [3, 13, mdc] .L))) (.W mbr lag (.B (.W mbg
  [3, 5, 113, mdc] .L) (.W mbg [3, 5, 11, 113, mdc] .L))))) (.W mcl [3] (.B (.W mbr
  lal (.B (.W mbg [3, 5, 13, 71, mdc] .L) (.W mbg [3, 13, 71, mdc] .L))) (.W mbr
  laf (.B (.W mbg leq .L) (.W mbg [3, 5, 11, 71, 113, mdc]
  .L))))))))))))) (.W mcp [5] (.B (.J 373451 (.W mal [3] (.B (.J 1298067 (.W 2596133 lai
  (.W 5192265 laa (.W mbr laf (.B (.W mad [3, 113, mdc] (.B (.W mak
  [3, 5, 79, 887] .L) (.W mak [3, 5, 79, 887] .L))) (.W mad [3, 113, mdc] (.B (.W mak
  [3, 5, 11, 79, 887] .L) (.W mak [3, 11, 79, 887] .L)))))))) (.W mba [3, 7, 17] (.B (.W mai
  [3] (.B (.W mao [3] (.B (.J 2142789 (.W 4285577 lab (.W 8571153 lal (.W mbr [] (.B (.W
  mbg ldm (.W mdm lch (.W 73802745 laa .L))) (.W mbg les
  (.W mdm lch .L))))))) (.W map laa (.W 8387573 [3] (.W mbr [5, 47] (.B (.W
  mbg ldm .L) (.W mbg les .L))))))) (.W mao [3] (.B (.W map
  laa (.W 8387573 lab (.W mbr [47] (.B (.W mbg ldm .L) (.W mbg
  les .L))))) (.W map laa (.W 8387573 lab .L)))))) (.W mai [3] (.B (.W
  mac lai (.W mdy laa (.W mbr laf .L))) (.W mac lai (.W
  mdy laa (.W mbr laf .L)))))))))) (.W mbt [5] (.B (.W mbz [3] (.B (.W mal
  [] (.B (.J 774920 (.W maj [17] (.B (.J 2969308 (.W mcl lbp (.B (.J 7134983 (.W mbr
  laj (.B (.J 31488670 (.W met lah (.B (.J 139287111 (.W 278574221 lbj (.W
  557148441 lbh (.W 1114296881 [3, 43] (.W mdr [] (.B (.W mcy [3, 53] (.B (.W
  mar [] (.B (.W mav [3, 5, 37, 9241] .L) (.W mav [3, 5, 37] .L))) (.W mar []
  (.B (.W mav [3, 5, 37, 9241] .L) (.W mav [3, 5, 37] .L))))) (.W mcy [3, 53]
  .L))))))) (.W 81373455 [3, 7, 29] (.W 162746909 lat (.W 162746911 [] (.B (.W mdd
  [3, 5, 17, 281] (.W mef lbh .L)) (.W mdd lay (.W mef lbh
  .L))))))))) (.W mbg [3, 13, 1447] (.W mdm lah (.W met [5] (.B (.W 81373455
  [3, 7, 29] (.W 162746909 [3, 7, 13, 173] .L)) (.W 81373455 [3, 29] (.W 162746909 [3, 7, 13, 173]
  .L))))))))) (.W mbr laj (.B (.W mbg ldk (.W mdm lav (.W
  may [3] (.B (.W maz lef .L) (.W maz [3, 5, 7, 23, 29] .L))))) (.W mbg
  [3, 5, 11, 113, 1447] (.W mdm lav (.W may lab (.B (.W maz lef
  .L) (.W maz [3, 5, 7, 23, 29] .L)))))))))) (.W mbk [3] (.W mam laa (.B (.W mbh
  lbp (.W mbr lal (.B (.W mad lej (.B (.W mak lbx .L) (.W
  mak lbx .L))) (.W mad lej (.B (.W mak [3, 5, 11, 2357] .L) (.W
  mak [3, 11, 2357] .L)))))) (.W mcl lbp (.B (.W mbr lal (.B (.W mad
  [13, 1447] .L) (.W mad [13, 1447] .L))) (.W mbr lal (.B (.W mad ldk .L)
  (.W mad ldk .L))))))))))) (.W maq lcz (.W mdg [3] (.W mam
  lbn (.B (.W mbh lbp .L) (.W mcl lbp .L))))))) (.W mal [] (.B (.W maj
  lcz (.B (.W mbk lbe (.W mam lbn (.B (.W mbh lab (.W mbr
  lcf .L)) (.W mcl lab (.B (.W mbr [7, 47, 137] .L) (.W mbr lcf
  .L)))))) (.W mbk lcc (.W mam laa (.B (.W mbh lab (.W mbr lft .L))
  (.W mcl lab .L)))))) (.W maq lcz (.W mdg lcc (.W mam lbn (.B (.W
  mbh lab .L) (.W mcl lab .L))))))))) (.W mcg [3] (.W mal [3] (.B (.W mba
  [5, 7, 17] (.B (.W maj [] (.B (.W mao [3] (.B (.W mam lbn (.B (.W mbh lab .L) (.W
  mcl lab .L))) (.W mam lbn (.B (.W mbh lab .L) (.W mcl lab .L))))) (.W
  mao [3] (.B (.W mam laa (.B (.W mbh lab .L) (.W mcl lab .L))) (.W mam
  laa (.B (.W mbh lab .L) (.W mcl lab .L))))))) (.W maj [] (.B (.W mbk
  ldo (.W mam lbn (.B (.W mbh laa .L) (.W mcl laa .L)))) (.W mbk
  lgh (.W mam laa .L)))))) (.W mba [5, 7, 17] (.B (.W mao [3] .L) (.W 2096895
  lgh .L))))))))))))) (.W mbo [3] (.B (.W mcp [3] (.B (.W mbt [5] (.B (.W mbz lbo
  (.B (.W mal [3] (.B (.J 773445 (.W maj [13, 17] (.B (.J 2947765 (.W maa ldc (.B (.J
  9918706 (.W 19837411 [3, 7, 113, 1447] (.W maf lgi (.B (.W mah [3, 5, 7, 11, 17, 29, 31]
  (.W mbq las (.W 146454367 [7, 13] (.B (.W mec law .L) (.W mec
  [3, 5, 7, 17, 43, 131] .L))))) (.W mah [3, 5, 7, 11, 29, 31] (.W mbq las (.W
  146454367 [7, 13, 229] (.B (.W mec lbw .L) (.W mec [3, 7, 17, 43, 131] .L)))))))))
  (.W mab lab (.W mbs lca (.W mco [3, 7, 71, 79] (.B (.W mcu
  lah .L) (.W mcu ldx .L)))))))) (.W mbd [3] (.B (.J 2348786 (.W maa
  lbp (.B (.J 5338130 (.W 10676259 [3, 7, 13, 47] (.W mad lej (.B (.W maf
  lgi (.B (.W mah lel (.W mbq las (.W meb
  [3, 5, 7, 17, 19, 43, 283] .L))) (.W mah [3, 5, 11, 29, 31] (.W mbq las (.W meb
  [3, 7, 17, 19, 43, 229, 283] .L))))) (.W maf lgi (.B (.W mah lel (.W
  mbq leo .L)) (.W mah [3, 5, 11, 29, 31] (.W mbq leo .L))))))))
  (.W mab lab (.W mbs [3, 13, 47, 113, 1447] (.W mad [71] (.B (.W mco lgi (.B
  (.W mcu lah .L) (.W mcu lav .L))) (.W mco lgi (.B (.W mcu
  lah .L) (.W mcu lav .L)))))))))) (.W mai [] (.B (.J 1950995 (.W 3901989
  laa (.W maa ldc (.B (.W mab laa (.W mbs lca (.W
  mad [] (.B (.W maf lac (.B (.W mah [3, 5, 7, 17, 29, 31] (.W mbq las
  .L)) (.W mah lcr (.W mbq las .L)))) (.W maf lac (.B (.W
  mah [3, 5, 7, 17, 29, 31] (.W mbq leo .L)) (.W mah lcr
  .L))))))) (.W mab lab (.W mbs lca (.W mad [71] (.B (.W mco
  lac (.B (.W mcu lah .L) (.W mcu lam .L))) (.W mco lac (.B .L (.W
  mcu lam .L))))))))))) (.W mac lac (.W maa lbp (.B (.W mab
  laa (.W mbs ldz (.W mad [] (.B (.W maf [3, 7, 79] .L) (.W
  maf [3, 7, 79] .L))))) (.W mab lab (.W mbs ldz .L)))))))))))) (.W
  maq lbw (.W mbd [3] (.B (.W mai [] (.B (.W mac laa (.W maa ldc
  (.B (.W mab lac (.W mbs ldp .L)) (.W mab [3] (.W mbs
  ldp .L))))) (.W mac laa (.W maa lbp (.B (.W mab
  laa .L) (.W mab lab .L)))))) (.W mai [] (.B (.W mac laa (.W maa ldc
  (.B (.W mab laa .L) (.W mab lab .L)))) (.W mac lac (.W maa lbp (.B
  (.W mab laa .L) (.W mab lab .L))))))))))) (.W mal [3] (.B (.W maj lbw
  (.B (.W mbd [3] (.B (.W mai [] (.B (.J 1668591 (.W 3337181 lad (.W maa lab (.B
  (.W mab [3, 7, 137] (.W mbs lbg (.W maf [3, 761] (.B (.W mah
  [3, 5, 17, 31, 61] .L) (.W mah lcn .L))))) (.W mab [3, 137] (.W mbs
  lbg (.W mco lgh .L))))))) (.W mac lad (.W maa lab (.B (.W
  mab lbs (.W mbs lbg .L)) (.W mab lcg (.W mbs
  lbg .L))))))) (.W mai [] (.B (.W mac lad (.W maa lab (.B (.W
  mab lbs (.W mbs ldg .L)) (.W mab lcg (.W mbs
  ldg .L))))) (.W mac lad (.W maa lab (.B (.W mab lbs
  (.W mbs ldg .L)) (.W mab lcg .L)))))))) (.W mbd [3] (.B (.W
  mai [] (.B (.W mac lad (.W maa lab (.B (.W mab lbs (.W mbs
  lbg .L)) (.W mab lcg (.W mbs lbg .L))))) (.W mac
  lad (.W maa lab (.B (.W mab lbs (.W mbs [3, 13, 47, 113] .L)) (.W
  mab lcg .L)))))) (.W mai [] (.B (.W mac lad (.W maa lab (.B (.W
  mab lbs .L) (.W mab lcg .L)))) (.W mac lat (.W maa lab (.B
  (.W mab lbs .L) (.W mab lcg .L)))))))))) (.W maq lbw (.W mbd
  [3] (.B (.W mai [] (.B (.W mac lad (.W maa lab (.B (.W mab [3, 7, 137] .L)
  (.W mab [3, 137] .L)))) (.W mac lad (.W maa lab .L)))) (.W mai [] (.B (.W
  mac lad (.W maa lab .L)) (.W mac lat (.W maa lab .L)))))))))))
  (.W mcg lbo (.W mal [3] (.B (.W mba lbj (.B (.W maj [13] (.B (.W mbd [3]
  (.B (.W mai [] (.B (.W mao [3] (.B (.W map laa (.W maa [] (.B (.W mab lac
  .L) (.W mab [3] .L)))) (.W map laa (.W maa [3] (.B (.W mab laa .L) (.W
  mab lab .L)))))) (.W mao [3] (.B (.W map laa (.W maa [] (.B (.W mab
  laa .L) (.W mab lab .L)))) (.W map laa (.W maa [3] (.B (.W mab laa
  .L) (.W mab lab .L)))))))) (.W mai [] (.B (.W mao [3] (.B (.W map laa (.W
  maa [] (.B (.W mab laa .L) (.W mab lab .L)))) (.W map laa .L))) (.W
  mao [3] (.B (.W map laa .L) (.W map laa .L))))))) (.W mbd [3] (.B (.W
  mai [] (.B (.W mao [3] (.B (.W map laa (.W maa [] (.B (.W mab laa .L)
  (.W mab lab .L)))) (.W map laa .L))) (.W mao [3] (.B (.W map laa .L) (.W
  map laa .L))))) (.W mai [] (.B (.W mao [3] (.B (.W map laa .L) (.W map
  laa .L))) (.W mao [3] (.B (.W map laa .L) (.W map laa .L))))))))) (.W
  maj [13] (.B (.W mbd [3] (.B (.W mai [] (.B (.W mac lai (.W maa laa
  .L)) (.W mac lai (.W maa laa .L)))) (.W mai [] (.B (.W mac
  lai (.W maa laa .L)) (.W mac lai (.W maa laa .L)))))) (.W
  mbd [3] (.B (.W mai [] (.B (.W mac lai (.W maa laa .L)) (.W mac
  lai (.W maa laa .L)))) (.W mai [] (.B (.W mac lai (.W maa
  laa .L)) (.W mac lcu (.W maa laa .L)))))))))) (.W mba lbj (.B (.W
  mbd lcc (.B (.W mai [] (.B (.W mao [3] (.B (.W map laa .L) (.W map
  laa .L))) (.W mao [3] (.B (.W map laa .L) (.W map laa .L))))) (.W mai
  [] (.B (.W mao [3] (.B (.W map laa .L) (.W map laa .L))) (.W mao [3]
  .L))))) (.W mbd lcc (.B (.W mai [] (.B (.W mac lai .L) (.W mac
  lai .L))) (.W mai [] (.B (.W mac lai .L) (.W mac lcu
  .L)))))))))))) (.W mbt [5] (.B (.W mbz lbo (.B (.W mal [3] (.B (.W maj
  law (.B (.W mbd [3] (.B (.W mbn laa (.W mam [] (.B (.W maa ldc .L)
  (.W maa ldc .L)))) (.W mbn laa (.W mam [3] (.B (.W maa ldc .L) (.W
  maa ldc .L)))))) (.W mbd [3] (.B (.W mbn laa (.W mam [] (.B (.W maa
  ldc .L) (.W maa ldc .L)))) (.W mbn lac (.W mam [3] .L)))))) (.W maq
  law (.W mbd [3] (.B (.W mbn laa .L) (.W mbn lac .L)))))) (.W mal [3]
  (.B (.W maj law (.B (.W mbd [3] (.B (.W mbn lad (.W mam [] .L))
  (.W mbn lad .L))) (.W mbd [3] (.B (.W mbn lad .L) (.W mbn
  lat .L))))) (.W maq law (.W mbd [3] (.B (.W mbn lad .L) (.W
  mbn lat .L)))))))) (.W mcg lbo (.W mal [3] (.B (.W mba lay (.B (.W
  maj [13] (.B (.W mbd [3] (.B (.W mao [3] .L) (.W mao [3] .L))) (.W mbd [3] (.B (.W
  mao [3] .L) (.W mao [3] .L))))) (.W maj [13] (.B (.W mbd [3] (.B (.W mbn
  lai .L) (.W mbn lai .L))) (.W mbd [3] (.B (.W mbn lai .L) (.W
  mbn lcu .L))))))) (.W mba lay .L)))))))) (.W mcp [3] (.B (.W mbt [5] (.B
  (.W mbz lab (.B (.W mal [] (.B (.W maj lbj (.B (.W mbd [3] (.B (.W mai [] (.B
  (.W mac laa .L) (.W mac laa .L))) (.W mai [] (.B (.W mac laa .L) (.W
  mac laa .L))))) (.W mbd [3] (.B (.W mai [] (.B (.W mac laa .L) (.W mac
  laa .L))) (.W mai [] (.B (.W mac laa .L) (.W mac lac .L))))))) (.W maq
  lbj (.W mbd [3] (.B (.W mai [] (.B (.W mac laa .L) (.W mac laa .L)))
  (.W mai [] .L)))))) (.W mal [] (.B (.W maj lbj (.B (.W mbd [3] (.B (.W mai []
  (.B (.W mac lad .L) (.W mac lad .L))) (.W mai [] (.B (.W mac
  lad .L) (.W mac lad .L))))) (.W mbd [3] (.B (.W mai [] (.B (.W mac
  lad .L) (.W mac lad .L))) (.W mai [] (.B (.W mac lad .L) (.W
  mac lat .L))))))) (.W maq lbj .L))))) (.W mcg lab (.W mal [3] (.B (.W
  mba lbj .L) (.W mba lbj .L)))))) (.W mbt [5] (.B (.W mbz lab (.B (.W mal []
  (.B (.W maj lay .L) (.W maq lay .L))) (.W mal [] (.B (.W maj lay
  .L) (.W maq lay .L))))) (.W mcg lab (.W mal [3] (.B (.W mba lay .L) (.W
  mba lay .L))))))))))))) (.W mei [] (.B (.J 41767 (.W 75181 laa (.B (.J 93974 (.W
  mbo [3] (.B (.J 332023 (.W mal [3] (.B (.J 905397 (.W mba [5] (.B (.J 6635864 (.W mbm
  laf (.B (.J 21376481 (.W may lds (.B (.J 44654091 (.W man lal (.B (.J
  133456296 (.W 266912591 lam (.W 533825181 [3, 7, 29, 307] (.W mch [7] (.B (.W
  mbc [3, 7, 19, 29, 233] (.W mcx las (.W mar [3] (.B (.W mav
  [3, 5, 17, 59, 9241] .L) (.W mav [3, 5, 17, 59] .L))))) (.W mbc [3, 7, 19, 233] (.W
  mcx las (.W mar lac (.B (.W mav [3, 5, 17, 59, 9241] .L) (.W mav
  [3, 5, 17, 59] .L)))))))))) (.W mag [3, 5, 349] (.W mbv laa (.W mdp
  [3, 5, 7, 11, 29, 307] (.W 1073733617 [3, 7, 19, 233] .L))))))) (.W man lal (.B (.W mag
  [3, 5, 13, 31] (.W mbv laa (.W mch [3, 7, 29, 251] (.B (.W mbc
  [3, 7, 19, 23, 29, 233] .L) (.W mbc [3, 7, 19, 23, 233] .L))))) (.W mag [3, 5, 13, 349]
  (.W mbv laa (.W mdp [3, 5, 7, 11, 29, 251] .L)))))))) (.W mad ldo (.B (.W
  mbj [3] (.B (.J 25115673 (.W 50231345 [3, 5, 7, 11, 29, 31] (.W man [3] (.B (.W mag
  lah (.W mbx [7, 13, 19] (.B (.W mat [3, 41] (.W mch [7] (.B (.W mbc
  [3, 5, 11, 29, 233] .L) (.W mbc [3, 5, 11, 233] .L)))) (.W mat [3] (.W mch lac
  (.B (.W mbc [3, 5, 7, 11, 29, 233] .L) (.W mbc ldl .L))))))) (.W mag
  lab (.W mbx [3, 7, 13, 19] (.B (.W mat [3, 11, 41] (.W mcn ldl .L))
  (.W mat lbq (.W mcn ldl .L))))))))) (.W mbw lcr (.W
  may [3] (.B (.W man lal (.B (.W mag lam (.W mbv lcq
  (.W mch [3, 5, 7, 307] .L))) (.W mag [3, 5, 7, 349] (.W mbv lcq (.W
  mdp [3, 5, 7, 11, 307] .L))))) (.W man lal (.B (.W mag ldy (.W
  mbv lcq .L)) (.W mag [3, 5, 7, 13, 349] (.W mbv lcq
  .L))))))))) (.W mbj [3] (.B (.W mbw [3, 7, 11, 29, 31] (.W man [3] (.B (.W mag
  lah (.W mbx lat (.B (.W mat lba .L) (.W mat lac .L)))) (.W
  mag lab (.W mbx lat (.B (.W mat [3, 7, 11, 41] .L) (.W mat lap
  .L))))))) (.W mbw [3, 7, 29, 31] (.W may [3] (.B (.W man lal (.B (.W mag
  lam (.W mbv lad .L)) (.W mag [3, 5, 7, 349] (.W mbv lad
  .L)))) (.W man lal (.B (.W mag ldy .L) (.W mag [3, 5, 7, 13, 349]
  .L))))))))))))) (.W maj [13] (.B (.J 6630821 (.W mbm laj (.B (.J 21324238 (.W may
  lah (.B (.J 44426722 (.W man lao (.B (.J 131445766 (.W 262891531 ldy
  (.W 525783061 [3, 5, 7, 29, 307] (.W mch [3] (.B (.W mbc [3, 5, 7, 19, 29, 233] (.W
  mcx lbz (.W mcy [] (.B (.W mar [] (.B (.W mav [3, 5, 9241, mdx]
  .L) (.W mav [3, 5, mdx] .L))) (.W mar [] (.B (.W mav ldu .L)
  (.W mav [3, 5, 19, mdx] .L))))))) (.W mbc [3, 5, 7, 19, 233] (.W mcx
  lbz (.W mcy [7] (.B (.W mar [] (.B (.W mav [3, 5, 9241, mdx] .L) (.W
  mav [3, 5, mdx] .L))) (.W mar [] (.B (.W mav ldu .L) (.W
  mav [3, 5, 19, mdx] .L)))))))))))) (.W mag lem (.W mbv lad
  (.W mdp [3, 5, 11, 29, 307] (.W 1073733617 [3, 5, 7, 19, 233] .L))))))) (.W man lao
  (.B (.W mag [3, 5, 11, 13, 31] (.W mbv lad (.W mch [3, 5, 29, 251] (.B (.W
  mbc [3, 5, 7, 19, 23, 29, 233] .L) (.W mbc [3, 5, 7, 19, 23, 233] .L))))) (.W mag
  [3, 5, 11, 13, 349] (.W mbv lad (.W mdp [3, 5, 11, 29, 251] .L)))))))) (.W
  mbp lar (.W mbj [3] (.B (.W mbw ldx (.W man [11] (.B (.W
  mag lch (.W mbx [7, 13] (.B (.W mat lba .L) (.W mat lac .L))))
  (.W mag [3] (.W mbx lat (.B (.W mat [3, 7, 11, 41] .L) (.W mat
  lap .L))))))) (.W mbw lam (.W may [3] (.B (.W man lao (.B (.W
  mag ldx (.W mbv lad .L)) (.W mag [3, 5, 7, 11, 349] (.W
  mbv lad .L)))) (.W man lao (.B (.W mag [3, 7, 11, 13, 31] .L) (.W
  mag [3, 7, 11, 13, 349] .L)))))))))))) (.W mbk [3] (.W mbl lac (.B (.W mam [] (.B
  (.J 3348429 (.W maa [7] (.B (.J 16603834 (.W mad [3, mdc] (.B (.J 1606956859 (.W mar
  [3, 17, 31, 14923] (.B (.J 6384352537 (.W 12768705073 [3, 5, 7, 17, 43] (.W meh [3, 5, 7, 59]
  (.B (.W 39416479743 ldj (.W 78832959485 ldi (.W
  mcv [3, 5, 887] (.B (.W mdh lcx .L) (.W mdh
  lcx .L))))) (.W 37491846943 [3, 5, 7, 31, 33773] (.B (.W 74983693887
  [3, 5, 7, 11, 17] (.W mcv [3, 887] (.B (.W 274875744255 [3, 5, 11, 23, 47, 223] .L) (.W
  274875744255 [3, 5, 23, 47, 223, 347] .L)))) (.W mej [] (.B (.W mek
  [3, 5, 7, 17, 89, 1171] (.B (.W mcv [3, 887] (.B (.W mdh leh .L)
  (.W mdh leh .L))) (.W mcv [3, 887] .L))) (.W mel
  ldi (.W mcv [3, 5, 17, 887] .L)))))))))) (.W 4085219953 [3, 113, 151]
  (.B (.W 8170439907 lec (.W 16340879813 laa (.W meh lac (.B (.W
  32681759623 [5] (.B (.W 65363519247 ldv .L) (.W 65363519247 ldv
  .L))) (.W 32681759623 [5] (.B (.W mej [3, 31, 33773] (.B (.W mek lab .L) (.W
  mel lbo .L))) (.W mej [3, 31, 33773] (.B (.W mek [3] .L) (.W mel
  lbo .L))))))))) (.W 8170439907 lec (.W 16340879813 [3, 5, 7, 17, 43] (.W
  meh [3, 5, 7, 59] (.B (.W 39416479743 ldj .L) (.W 37491846943
  [3, 5, 7, 31, 33773] .L)))))))))) (.W maf ldw (.B (.W mah [3, 11, 17, 31, 47]
  (.W mbq lcl (.W meb laa (.W 536866673 [3, 5, 7, 13, 17] (.W mdf
  [3, 19, 233] .L))))) (.W mah lcv (.W mbq lcl (.W meb
  [3, 5, 7, 229] (.W 536866673 [3, 5, 7, 13, 17] .L))))))))) (.W mas lab (.B (.J 11011323 (.W
  mad lar (.B (.J 32040143 (.W 64080285 lbk (.W man [11] (.B (.W
  mag lav (.W mca [7, 19] (.B (.W mcr lda (.W mch lbe
  (.B (.W mbc ldd (.W mep [3] (.B (.W mar [3, 5, 17, 14923] (.B (.W
  mav [3, 5, 7, 151, 9241, mdx] .L) (.W mav [3, 5, 7, 151, mdx] .L))) (.W mar
  [3, 5, 17, 14923] (.B (.W mav [3, 5, 151, 9241, mdx] .L) (.W mav [3, 5, 151, mdx]
  .L)))))) (.W mbc [3, 5, 19, 233] (.W mep [3] (.B (.W mar [3, 5, 7, 17, 14923] .L)
  (.W mar [3, 5, 7, 17, 14923] .L))))))) (.W mcr laa (.W mch lbe (.B (.W
  mbc ldd (.W mcx lbz .L)) (.W mbc ldd (.W
  mcx lbz .L)))))))) (.W mag lem (.W mca ldq (.B (.W
  mcr [3, 5, 7, 11, 23] (.W 615882365 [3, 5, 13, 233] (.W mep [3, 19, 8941] .L))) (.W
  mcr laq (.W 615882365 [3, 5, 13, 233] .L))))))))) (.W mak lbx (.W
  man [3, 11, 31, 47, 61] (.B (.W mag lav (.W mca lac (.B (.W mcr
  lda .L) (.W mcr laa .L)))) (.W mag lem (.W mca lac (.B
  (.W mcr [3, 5, 7, 11, 23] .L) (.W mcr laq .L)))))))))) (.W mbe lag
  (.W mad lar (.B (.W mak ldw (.W man lcv (.B (.W
  mag [3, 5, 11, 13, 31] .L) (.W mag [3, 5, 11, 13, 349] .L)))) (.W mak ldw
  (.W man lcv .L)))))))))) (.W maa [7] (.B (.W mas lab (.B (.W mbf
  laj (.B (.W mad lbc (.B (.W mbj lfs (.B (.J 36003466 (.W 72006931
  lbq (.W mcd [] (.B (.W maw [3, 7, 19, 43, 229] (.W mbx [] (.B (.W mat
  lba (.W mcn lak (.W 1248153657 las (.W mar [3, 17, 31] .L)))) (.W
  mat lac (.W mcn lak (.W 1248153657 ldq .L)))))) (.W maw
  [3, 7, 19, 229] (.W mbx [3] (.B (.W mat lba (.W mcn lak (.W
  meo lew .L))) (.W mat lac (.W mcn lak .L))))))))) (.W maf
  lab (.B (.W may lah (.B (.W mcd [3, 11, 17, 47] (.B (.J 84226348 (.W 168452695
  [3, 7, 11, 19, 43] (.W 336905389 [3, 5, 7, 307] (.W 673810777 lbh (.W mdf lew (.B
  (.W 2147466687 lbz .L) (.W 2147466687 lbz .L))))))) (.W maw [3, 5, 7, 11, 19]
  (.W mcb laa (.W mdq lde (.W mdf lew .L)))))) (.W mcd
  [3, 11, 17, 47] (.B (.W maw [3, 7, 11, 13, 19, 43] (.W mcb laa (.W mdq
  [3, 5, 233, 251] .L))) (.W maw [3, 7, 11, 13, 19] (.W mcb laa (.W mdq
  [3, 5, 7, 233, 251] .L))))))) (.W may lah (.B (.W mcd lao (.B (.W maw
  [3, 5, 7, 11, 19, 43, 229] (.W mcb laa (.W mdq lde .L))) (.W
  maw [3, 5, 7, 11, 19, 229] (.W mcb laa (.W mdq lde .L))))) (.W
  mcd lao (.B (.W maw [3, 7, 11, 13, 19, 43, 229] (.W mcb laa .L)) (.W
  maw [3, 7, 11, 13, 19, 229] (.W mcb laa .L)))))))))) (.W mbj lfs (.B (.W
  maf [3] (.B (.W mah [3, 11, 17, 31] (.W mcd lab (.B (.W maw [3, 7, 43] (.W
  mbx [] (.B (.W mat lbb (.W mcn lbh .L)) (.W mat laa (.W
  mcn lbh .L))))) (.W maw lac (.W mbx [3] (.B (.W mat lbb
  (.W mcn [3, 233] .L)) (.W mat laa .L))))))) (.W mah lev (.W mcd
  lab (.B (.W maw [3, 7, 43, 229] (.W mbx [] (.B (.W mat lba .L) (.W
  mat lac .L)))) (.W maw [3, 7, 229] (.W mbx [3] (.B (.W mat lba .L)
  (.W mat lac .L))))))))) (.W maf lab (.B (.W may lch (.B (.W mcd
  lci (.B (.W maw [3, 5, 7, 11, 43] (.W mcb laa .L)) (.W maw
  laq (.W mcb laa .L)))) (.W mcd lci (.B (.W maw
  [3, 7, 11, 13, 43] (.W mcb laa .L)) (.W maw lco (.W mcb laa
  .L)))))) (.W may lch (.B (.W mcd lan (.B (.W maw [3, 5, 7, 11, 43, 229]
  (.W mcb laa .L)) (.W maw [3, 5, 7, 11, 229] (.W mcb laa .L)))) (.W
  mcd lan (.B (.W maw [3, 7, 11, 13, 43, 229] .L) (.W maw [3, 7, 11, 13, 229]
  .L))))))))))) (.W mad lbc (.B (.W mbj [3] (.B (.W maf [3] (.B (.W mah
  [5, 11, 17, 31, 61] (.W mbq [3] (.W mca [7, 19] (.B (.W mbx [] (.B (.W mat
  [3, 5, 7, 23, 41] .L) (.W mat lda .L))) (.W mbx [] (.B (.W mat
  lbb .L) (.W mat laa .L))))))) (.W mah [3, 5, 11, 31, 61] (.W mbq [3]
  .L)))) (.W maf lab (.B (.W may lcn (.B (.W maz lci (.W
  mca [3, 7, 11, 19] .L)) (.W maz [3, 11, 13, 17, 47] (.W mca [3, 7, 11, 19] .L)))) (.W
  may lcn (.B (.W maz lan (.W mca [3, 7, 11, 19, 229] .L)) (.W
  maz [3, 11, 13, 47] (.W mca [3, 7, 11, 19, 229] .L)))))))) (.W mbj [3] (.B (.W maf
  [3] (.B (.W mah [3, 11, 17, 31, 61] (.W mbq lab .L)) (.W mah [3, 11, 31, 61] (.W
  mbq lab .L)))) (.W maf lab (.B (.W may [3, 31, 61] (.B (.W maz
  lci (.W mca lap .L)) (.W maz lbt (.W mca
  lap .L)))) (.W may [3, 31, 61] (.B (.W maz lan (.W mca
  [3, 7, 11, 229] .L)) (.W maz [3, 5, 11, 13, 47] .L))))))))))) (.W mbe laj (.W mad
  lbc (.B (.W mbj [3, 37] (.B (.W maf [3] (.B (.W mah [3, 5, 11, 17, 31] .L) (.W
  mah lav .L))) (.W maf lab (.B (.W may lah (.B (.W maz
  lbt .L) (.W maz [3, 11, 13, 17, 47] .L))) (.W may lah (.B (.W
  maz [3, 5, 11, 13, 47] .L) (.W maz [3, 11, 13, 47] .L))))))) (.W mbj [3, 37] (.B (.W
  maf [3] (.B (.W mah [3, 11, 17, 31] .L) (.W mah lev .L))) (.W maf lab
  (.B (.W may lch (.B (.W maz lbt .L) (.W maz
  lbt .L))) (.W may lch .L)))))))))) (.W mas lab (.B (.W mbf
  laj (.B (.W mad lar (.B (.W mbj lfs (.B (.W mbw lav
  (.W man [11] .L)) (.W mbw lah (.W may [3] (.B (.W man lao .L) (.W
  man lao .L)))))) (.W mbj lfs (.B (.W mbw lev (.W man [11]
  .L)) (.W mbw lah (.W may [3] (.B (.W man lao .L) (.W man lao
  .L)))))))) (.W mad lar (.B (.W mbj [3] (.B (.W mbw [3, 5, 11, 31, 61] (.W
  man [11] .L)) (.W mbw lcn (.W may [3] (.B (.W man lao .L) (.W
  man lao .L)))))) (.W mbj [3] (.B (.W mbw [3, 11, 31, 61] .L) (.W mbw
  lcn .L))))))) (.W mbe laj (.W mad lar (.B (.W mbj [3, 37]
  (.B (.W mbw lav .L) (.W mbw lah .L))) (.W mbj [3, 37] (.B (.W mbw
  lev .L) (.W mbw lah .L)))))))))))) (.W mam [] (.B (.W maa [7] (.B (.W
  mab laa (.W mbm lal (.B (.W mad lbc (.B (.W maf lcd
  (.B (.W mah [3, 5, 11, 17, 31, 47] .L) (.W mah [3, 5, 11, 31, 47] .L))) (.W maf
  lcd (.B (.W mah [3, 11, 17, 31, 47] .L) (.W mah lcv .L))))) (.W
  mad lbc (.B (.W maf lbx (.B (.W mah [3, 5, 7, 11, 17, 31, 47] .L) (.W
  mah [3, 5, 7, 11, 31, 47] .L))) (.W maf lbx (.B (.W mah [3, 7, 11, 17, 31, 47]
  .L) (.W mah [3, 7, 11, 31, 47] .L)))))))) (.W mab laa (.W mbm lal (.B (.W
  mad lar (.B (.W mak lcd .L) (.W mak lcd .L)))
  (.W mad lar (.B (.W mak lbx .L) (.W mak lbx .L))))))))
  (.W maa [7] (.B (.W mab laa (.W mbm lal (.B (.W mad lbc (.B (.W
  mbj lek (.B (.W maf [3] .L) (.W maf lab .L))) (.W mbj lek (.B (.W
  maf [3] .L) (.W maf lab .L))))) (.W mad lbc (.B (.W mbj [3] (.B (.W
  maf [3] .L) (.W maf lab .L))) (.W mbj [3] (.B (.W maf [3] .L) (.W maf
  lab .L)))))))) (.W mab laa (.W mbm lal (.B (.W mad lar (.B (.W
  mbj lek .L) (.W mbj lek .L))) (.W mad lar .L))))))))))))))))
  (.W mba lbn (.B (.W mao lcc (.B (.W mbl lac (.B (.W mam [] (.B (.W maa
  lbn (.B (.W mas [3] (.B (.W mbf lag (.B (.W mbi [3, 5, 7, mdv] (.W maf
  [3, 2357] (.B (.W mah [3, 5, 17, 31, 47] (.W mcd [3] (.B (.W maw [3, 5, 7, 43] .L) (.W
  maw laa .L)))) (.W mah lbr (.W mcd [3] .L))))) (.W mbi laa
  (.W maf [3, 2357] (.B (.W mah [3, 5, 17, 31, 47, 61] .L) (.W mah lbk
  .L)))))) (.W mbe lag (.W mcj laa (.W maf [3, 37, 2357] .L))))) (.W
  mas [3] (.B (.W mbf laf (.B (.W mbi [3, 5, 7, 71, mdv] (.W mes [3, 31, 2357]
  .L)) (.W mbi lai (.W mes [3, 31, 2357] .L)))) (.W mbe laf (.W mcj
  lai (.W 38492649 [3, 31, 37, 2357] .L))))))) (.W maa lbn (.B (.W mas [3] (.B (.W
  mbf laj (.B (.W mbi [3, 5, 7, mdv] (.W mbj [] (.B (.W maf [3] .L) (.W
  maf [3] .L)))) (.W mbi laa (.W mbj [3] (.B (.W maf [3] .L) (.W maf [3]
  .L)))))) (.W mbe laj (.W mcj laa .L)))) (.W mas [3] (.B (.W mbf lal
  (.B (.W mbi [3, 5, 7, 71, mdv] .L) (.W mbi lai .L))) (.W mbe lal (.W
  mcj lai .L)))))))) (.W mam [] (.B (.W maa lbn (.B (.W mab laa (.W
  mbm [47] (.B (.W mbp [3, 5, 7, 1259] .L) (.W mbp laa .L)))) (.W mab lab (.W
  mbm lal (.B (.W mbp [3, 5, 7, 71, 1259] .L) (.W mbp lai .L)))))) (.W
  maa lbn (.B (.W mab lac (.W mbm [47] (.B (.W mbp [3, 5, 7, 1259] .L) (.W
  mbp laa .L)))) (.W mab [3] (.W mbm lal (.B (.W mbp [3, 5, 7, 71, 1259] .L)
  (.W mbp lai .L)))))))))) (.W mbl lac (.B (.W mam [] (.B (.W maa lac
  (.B (.W mas [3] (.B (.W mbf lag (.B (.W mbi [3, 5, mdv] (.W maf
  [3, 29, 2357] .L)) (.W mbi lab (.W maf [3, 29, 2357] .L)))) (.W mbe lag (.W
  mcj lab .L)))) (.W mas [3] (.B (.W mbf laf (.B (.W mbi [3, 5, 71, mdv] .L)
  (.W mbi ldo .L))) (.W mbe laf (.W mcj ldo .L)))))) (.W maa
  lac (.B (.W mas [3] (.B (.W mbf lag (.B (.W mbi [3, 5, mdv] .L) (.W mbi
  lab .L))) (.W mbe lag (.W mcj lab .L)))) (.W mas [3] (.B (.W mbf
  laf (.B (.W mbi [3, 5, 71, mdv] .L) (.W mbi ldo .L))) (.W mbe laf
  (.W mcj ldo .L)))))))) (.W mam [] (.B (.W maa lac (.B (.W mab laa (.W
  mbm [47] (.B (.W mbp leb .L) (.W mbp lab .L)))) (.W mab lab (.W
  mbm lal .L)))) (.W maa lac (.B (.W mab laa (.W mbm [47] .L)) (.W mab
  lab .L))))))))) (.W 2096895 lcc (.W mbl lac (.B (.W mam [] (.B (.W maa [7] (.B
  (.W mas [3] (.B (.W mbf lag .L) (.W mbe lag .L))) (.W mas [3] (.B
  (.W mbf lag .L) (.W mbe lag .L))))) (.W maa [7] (.B (.W mas [3] (.B
  (.W mbf laj .L) (.W mbe laj .L))) (.W mas [3] (.B (.W mbf laj .L)
  (.W mbe laj .L))))))) (.W mam [] (.B (.W maa [7] (.B (.W mab laa .L) (.W
  mab laa .L))) (.W maa [7] (.B (.W mab lac .L) (.W mab lac .L)))))))))))))
  (.W mcp [53] (.B (.J 227354 (.W mbt [23] (.B (.J 1714528 (.W mbl lat (.B (.J 5967034
  (.W 11934067 lft (.W 23868133 lff (.W 47736265 [3, 31, 761] (.W 95472529
  [3, 5, 13, 47] .L))))) (.W mci lac (.W mct [3, 5, 47, 137] (.W mbm [] (.B (.W mbp
  leb (.W mde [3, 31, 79, 761] .L)) (.W mbp lab (.W mde [3, 31, 79, 761]
  .L))))))))) (.W mcg lab (.W mal [3] (.B (.W mba laa (.B (.W maj [] (.B (.J
  1713493 (.W mao [3] (.B (.J 9371445 (.W mbm [] (.B (.J 358263133 (.W 716526265 lak
  (.W 1433052529 lbd (.W mcy lac (.B (.W mar [] (.B (.W mav
  [3, 5, 47, 9241, 21407] (.W mdu lac (.B (.W mcm [] (.B (.W mdb lef
  .L) (.W mdb laa .L))) (.W mcm [] (.B (.W mdb [3, 7, 29] .L) (.W
  mdb [3, 7, 31] .L)))))) (.W mav [3, 5, 47, 21407] (.W mdu lac (.B (.W
  mcm [] .L) (.W mcm [] .L)))))) (.W mar [] (.B (.W mav
  [3, 5, 19, 47, 9241, 21407] (.W mdu lac (.B (.W mcm [] (.B .L (.W mdb
  laa .L))) (.W mcm [] .L)))) (.W mav [3, 5, 19, 47, 21407] (.W mdu lac (.B
  (.W mcm [] .L) (.W mcm [] .L))))))))))) (.W mbp laa (.W mde
  [3, 5, 31, 79] (.W 76985337 lag (.W 153970673 lad .L))))))) (.W mbl lbn (.B
  (.J 5954527 (.W 11909053 lag (.W 23818105 lff (.W 47636209 lfe (.W
  95272417 [3, 5, 13, 47] (.W 156018241 lad .L)))))) (.W mci lac (.W mct
  lag (.W mbm [] (.B (.W mbp leb (.W mde [3, 5, 29, 31, 79] .L)) (.W
  mbp lab (.W mde [3, 5, 29, 31, 79] .L))))))))))) (.W mai [3] (.B (.J 1321140 (.W
  mao [3] (.B (.J 3571098 (.W 7142195 laa (.W mbm lal (.B (.W mad lbn (.B (.W
  mak leb (.W mck lbr (.W mdo las (.W mcw lac .L))))
  (.W mak lek (.W mck lbr (.W mdo lab .L))))) (.W mad lbn (.B
  (.W mak lab (.W mck [3, 5, 7, 31, 47] (.W mdo ldq .L))) (.W mak [3] (.W
  mck [3, 5, 7, 31, 47] .L)))))))) (.W mbl lac (.B (.J 2930332 (.W mas laa (.B (.J
  7494769 (.W mbf laf (.B (.J 33886303 (.W 67772605 laf (.W mcd [] (.B (.W
  maw [3, 5, 7, 43] (.W mcw [] (.B (.W mce laa (.W mcs lak (.W
  mdt lbd (.W mar las .L)))) (.W mce laa (.W mcs
  lak (.W mdt lbd .L)))))) (.W maw laa (.W mcw [3] (.B (.W
  mce laa (.W mcs ldt (.W meo lbd .L))) (.W mce
  laa (.W mcs ldt .L))))))))) (.W mad laa (.B (.W mak [3, 5, 29] (.W
  mck lbk (.W mdo las (.W mca [7] (.B (.W mcw [] (.B (.W
  mce laz .L) (.W mce laz .L))) (.W mcw [] (.B (.W mce lab .L)
  (.W mce lab .L)))))))) (.W mak [3, 29] (.W mck lbk (.W mdo
  lab .L)))))))) (.W mbe laf (.W mad laa (.B (.W mak [3, 5, 29, 37] (.W
  mck lbr .L)) (.W mak [3, 29, 37] (.W mck lbr .L)))))))) (.W
  mci laa (.W mct laf (.W mbm [] (.B (.W mad laa (.B (.W mak
  [3, 5, 29, 1259] .L) (.W mak [3, 29, 1259] .L))) (.W mad laa (.B (.W mak
  [3, 5, 29] .L) (.W mak [3, 29] .L)))))))))))) (.W mao [3] (.B (.W mbl lac (.B (.W
  mas laa (.B (.W mbf laf (.B (.W mad laa (.B (.W mak
  [3, 5, 79, mdv] (.W mck lbr .L)) (.W mak [3, 79, mdv] (.W mck
  lbr .L)))) (.W mad laa (.B (.W mak [3, 5, 79] (.W mck
  lbk .L)) (.W mak lgi (.W mck lbk .L)))))) (.W mbe
  laf (.W mad laa (.B (.W mak lff .L) (.W mak [3, 37, 79] .L))))))
  (.W mci laa (.W mct laf (.W mbm [] (.B (.W mad laa .L) (.W mad
  laa .L))))))) (.W mbl lac (.B (.W mas laa (.B (.W mbf laf (.B (.W
  mad lab (.B (.W mak [3, 5, 29, 79, mdv] .L) (.W mak [3, 29, 79, mdv] .L))) (.W
  mad lab (.B (.W mak [3, 5, 29, 79] .L) (.W mak [3, 29, 79] .L))))) (.W mbe
  laf (.W mad lab .L)))) (.W mci laa (.W mct laf (.W mbm [] (.B
  (.W mad lab .L) (.W mad lab .L))))))))))))) (.W maj [] (.B (.W mai [3] (.B (.J
  1320940 (.W mbl laa (.B (.J 2929348 (.W mas lac (.B (.J 7488336 (.W mbf laj
  (.B (.J 33755207 (.W 67510413 lan (.W mcd [] (.B (.W maw [3, 7, 11, 13, 43] (.W
  mcw [] (.B (.W mce laa (.W mcs lbh (.W mdt ldq (.W
  mcy [3, 14923] .L)))) (.W mce laa (.W mcs lbh (.W mdt
  lbd .L)))))) (.W maw lco (.W mcw [3] (.B (.W mce laa (.W
  mcs lbh (.W meo ldq .L))) (.W mce laa (.W mcs lbh
  .L))))))))) (.W mbi lbv (.W mes lah (.W 76985289 [3, 5, 11, 47, 61] (.W
  153970577 lco .L))))))) (.W mbe laj (.W mcj lbv (.W 38492649
  [3, 5, 31, 37] (.W 76985297 lan .L))))))) (.W mci laa (.W mct laj (.W
  mbm [] (.B (.W mbp [3, 5, 7, 1259, mdc] (.W mde lah .L)) (.W mbp
  lbv (.W mde lah .L))))))))) (.W mbl laa (.B (.W mas lac (.B
  (.W mbf lag (.B (.W mbi [3, 5, mdc, mdv] (.W mes [3, 5, 31, 79] .L)) (.W
  mbi lbc .L))) (.W mbe lag (.W mcj lbc .L)))) (.W mci
  lac (.W mct lag (.W mbm [] (.B (.W mbp [3, 5, 1259, mdc] .L) (.W mbp
  lbc .L))))))))) (.W mai [3] (.B (.W mbl lac (.B (.W mas laa (.B (.W
  mbf laj (.B (.W mad lbv .L) (.W mad lbv .L))) (.W mbe
  laj (.W mad lbv .L)))) (.W mci laa (.W mct laj .L)))) (.W
  mbl lac (.B (.W mas laa (.B (.W mbf lag .L) (.W mbe lag
  .L))) (.W mci laa (.W mct lag .L)))))))))) (.W mba laa (.B (.W
  mai [3] (.B (.W mao [3] (.B (.W mbl [7] (.B (.W mas laa (.B (.W mbf lal
  .L) (.W mbe lal .L))) (.W mci laa (.W mct lal .L)))) (.W mbl [7] (.B (.W
  mas laa (.B (.W mbf laf .L) (.W mbe laf .L))) (.W mci laa (.W
  mct laf .L)))))) (.W mao [3] (.B (.W mbl [7] (.B (.W mas laa (.B (.W
  mbf laf .L) (.W mbe laf .L))) (.W mci laa .L))) (.W mbl [7] (.B (.W
  mas lac .L) (.W mci lac .L))))))) (.W mai [3] (.B (.W mbl lac (.B (.W mas
  laa .L) (.W mci laa .L))) (.W mbl lac (.B (.W mas lac .L) (.W mci
  lac .L))))))))))))) (.W mbt [23] (.B (.W mbz [3] (.B (.W mal [] (.B (.W maj [5, 7, 17]
  (.B (.W mbk lab (.W mbl [7] (.B (.W mam [] (.B (.W mas lba (.B (.W mbf
  lag (.B (.W mbi [3, 5, 1447, mdv] .L) (.W mbi lcj .L))) (.W mbe
  lag (.W mcj lcj .L)))) (.W mas lba (.B (.W mbf laj (.B
  (.W mbi [3, 5, 1447, mdv] .L) (.W mbi lcj .L))) (.W mbe laj (.W mcj
  lcj .L)))))) (.W mam [] (.B (.W mbh lbb (.W mbm laj .L)) (.W
  mbh lba (.W mbm laj .L))))))) (.W mbk [3] (.W mbl lac (.B (.W mam
  [] (.B (.W mas lbb (.B (.W mbf laf .L) (.W mbe laf .L))) (.W
  mas lbb (.B (.W mbf lal .L) (.W mbe lal .L))))) (.W mam [] (.B (.W
  mbh lbb (.W mbm lal .L)) (.W mbh lbb (.W mbm lal
  .L))))))))) (.W maq lcz (.W mdg [3] (.W mbl [7] (.B (.W mam [] (.B (.W
  mas lba .L) (.W mas lba .L))) (.W mam [] (.B (.W mbh lbb .L)
  (.W mbh lba .L))))))))) (.W mal [] (.B (.W maj laa (.B (.W mbk lbe
  (.W mbl [7] (.B (.W mam [] (.B (.W mas lac (.B (.W mbf lck .L) (.W
  mbe lck .L))) (.W mas lac .L))) (.W mam [] (.B (.W mbh laa .L)
  (.W mbh lac .L)))))) (.W mbk lcc (.W mbl lac (.B (.W mam [] (.B (.W mas
  laa .L) (.W mas laa .L))) (.W mam [] (.B (.W mbh laa .L) (.W mbh
  laa .L)))))))) (.W maq laa (.W mdg lcc .L)))))) (.W mcg [3] (.W mal [3]
  (.B (.W mba lbn (.B (.W maj [] (.B (.W mao [3] (.B (.W mbl lbn (.B (.W mam []
  (.B (.W mas laa .L) (.W mas laa .L))) (.W mam [] .L))) (.W mbl lbn .L)))
  (.W mao [3] .L))) (.W maj [] (.B (.W mbk lab .L) (.W mbk [3] .L))))) (.W mba
  lbn (.B (.W mao [3] .L) (.W 2096895 [3] .L))))))))))))) (.W mbo [3] (.B (.W mcp [3] (.B
  (.W mbt [23] (.B (.W mbz laq (.B (.W mal [3] (.B (.W maj law (.B (.W
  mai lau (.B (.J 1416437 (.W 2832873 laa (.W maa [7, 41] (.B (.W mau [3] (.B (.W
  mae lfi (.W mbb lcy (.W maf [3] (.B (.W mah
  [5, 17, 29, 31, 47] (.W mbq [3] .L)) (.W mah [3, 5, 29, 31, 47] (.W mbq [3] .L))))))
  (.W mae laj (.W mbb lcy (.W maf lac (.B (.W mah
  [3, 5, 7, 17, 29, 31, 47] .L) (.W mah [3, 5, 7, 29, 31, 47] .L))))))) (.W mau [3] (.B (.W
  mae lfi (.W mbb ldf (.W mda lah .L))) (.W mae
  laj (.W mbb ldf (.W mda lam .L))))))))) (.W mac
  laa (.W maa lba (.B (.W mau [3] (.B (.W mae lcs (.W mbb
  lcj .L)) (.W mae lag (.W mbb lcj .L)))) (.W mau [3] (.B (.W
  mae lcs (.W mbb [3, 5, 71, 1447] .L)) (.W mae lag (.W mbb
  [3, 5, 71, 1447] .L))))))))) (.W mai lau (.B (.W mac laa (.W maa [7, 41] (.B (.W
  mau lab (.B (.W mae lfi (.W mad lcy .L)) (.W mae laj
  (.W mad lcy .L)))) (.W mau lab (.B (.W mae [3, 37, 47] (.W mad
  [5, 7, 71, 1447] .L)) (.W mae lal (.W mad ldf .L))))))) (.W mac lac
  (.W maa lba (.B (.W mau lab (.B (.W mae lcs .L) (.W mae
  lag .L))) (.W mau lab (.B (.W mae [3, 5, 37, 47] .L) (.W mae laf
  .L)))))))))) (.W maq law (.W mai lau (.B (.W mac laa (.W maa
  [7, 41] (.B (.W mau [3] .L) (.W mau [3] .L)))) (.W mac lac (.W maa lba
  .L))))))) (.W mal [3] (.B (.W maj lbe (.B (.W mai lau (.B (.W mac
  lad (.W maa lac (.B (.W mau [3] (.B (.W mae ldh .L) (.W
  mae lcf .L))) (.W mau [3] (.B (.W mae ldh .L) (.W mae
  lcf .L)))))) (.W mac lad (.W maa lac (.B (.W mau [3] (.B (.W
  mae lep .L) (.W mae lck .L))) (.W mau [3] (.B (.W mae
  lep .L) (.W mae lck .L)))))))) (.W mai lau (.B (.W
  mac lad (.W maa lac (.B (.W mau lab (.B (.W mae ldh .L)
  (.W mae lcf .L))) (.W mau lab (.B (.W mae [3, 37, 47, 137] .L) (.W mae
  lft .L)))))) (.W mac lat (.W maa lac .L)))))) (.W maq lbe (.W
  mai lau (.B (.W mac lad (.W maa lac .L)) (.W mac lat
  .L)))))))) (.W mcg laq (.W mal [3] (.B (.W mba lab (.B (.W maj [13] (.B (.W
  mai lau (.B (.W mao [3] (.B (.W map laa .L) (.W map laa .L))) (.W
  mao [3] (.B (.W map laa .L) (.W map laa .L))))) (.W mai lau (.B (.W
  mao [3] (.B (.W map laa .L) (.W map laa .L))) (.W mao [3] (.B (.W map
  laa .L) (.W map lac .L))))))) (.W maj [13] (.B (.W mai lau (.B (.W mac
  laa (.W maa [7] .L)) (.W mac laa .L))) (.W mai lau (.B (.W mac
  laa .L) (.W mac lac .L))))))) (.W mba lab (.B (.W mai lea (.B (.W
  mao [3] .L) (.W mao [3] .L))) (.W mai lea (.B (.W mac laa .L) (.W
  mac lac .L)))))))))) (.W mbt [23] (.B (.W mbz lap (.B (.W mal [3] (.B (.W
  maj law (.B (.W mbk lax (.W mam lac .L)) (.W mbk lau .L)))
  (.W maq law (.W mdg lau .L)))) (.W mal [3] (.B (.W maj lbe (.B
  (.W mbk len .L) (.W mbk lea .L))) (.W maq lbe (.W mdg
  lea .L)))))) (.W mcg lap (.W mal [3] (.B (.W mba lab (.B (.W maj [13]
  (.B (.W mao lau .L) (.W mao lau .L))) (.W maj [13] (.B (.W mbk lax
  .L) (.W mbk lau .L))))) (.W mba lab .L)))))))) (.W mcp [3] (.B (.W mbt [23] (.B
  (.W mbz laa (.B (.W mal [] (.B (.W maj lay (.B (.W mai lau (.B (.W
  mac laa .L) (.W mac laa .L))) (.W mai lau (.B (.W mac laa .L)
  (.W mac lac .L))))) (.W maq lay (.W mai lau .L)))) (.W mal [] (.B (.W
  maj lab (.B (.W mai lau (.B (.W mac lad .L) (.W mac lad
  .L))) (.W mai lau .L))) (.W maq lab .L))))) (.W mcg laa (.W mal [3] (.B (.W
  mba lab .L) (.W mba lab .L)))))) (.W mbt [23] (.B (.W mbz lac (.B (.W mal []
  (.B (.W maj lay .L) (.W maq lay .L))) (.W mal [] (.B (.W maj lab .L)
  (.W maq lab .L))))) (.W mcg lac .L)))))))))) (.W meu laa (.W mbo laa (.B
  (.W mcp lac (.B (.W mbt laz (.B (.W mbz lan .L) (.W mcg lan
  .L))) (.W mbt laz (.B (.W mbz lao .L) (.W mcg lao .L))))) (.W mcp
  lac (.B (.W mbt laz (.B (.W mbz lan .L) (.W mcg lan .L))) (.W
  mbt laz (.B (.W mbz lao .L) (.W mcg lao .L)))))))))))) (.W 36037 lac
  (.B (.W 72073 lac (.B (.W mbo lab (.B (.W mbt lab (.B (.W mbz lap .L) (.W
  mcg lap .L))) (.W mbt lab .L))) (.W mbo lab (.B (.W mbt lab .L) (.W mbt
  lab .L))))) (.W mei [] (.B (.W 75181 laa (.B (.W mbo lab (.B (.W mbt [3, 23, 53]
  (.B (.W mbz lap .L) (.W mcg lap .L))) (.W mbt [3, 23, 53] .L))) (.W mbo
  lab (.B (.W mbt lcw .L) (.W mbt lcw .L))))) (.W meu laa (.W mbo laa
  (.B (.W meq lac .L) (.W meq lac .L))))))))))))))) (.W 9397 [] (.B (.W 15583 [3] (.B (.J
  19238 (.W 20023 [] (.B (.J 490145 (.W mal [5] (.B (.J 7526644 (.W 15053287 laf (.W mad
  [3] (.B (.W mak [3, 5, 139] (.W may lch (.B (.W maz lah (.W mcq
  lbd (.W 328056825 [3, 5, 307, 313] .L))) (.W maz lch (.W mcq lbd (.W
  328056825 [3, 5, 313] .L)))))) (.W mak [3, 5, 139] (.W may lch (.B (.W maz
  lah (.W mcq laa .L)) (.W maz lah (.W mcq laa .L))))))))) (.W
  maq lab (.W mbu lab (.B (.W mam lac (.B (.W 4811263 lab (.B (.W mdj
  laf (.W 19245053 lac .L)) (.W mdj laf (.W 19245053 lac .L)))) (.W 4811263
  lab (.B (.W mdj laf .L) (.W mdj lal .L))))) (.W mam lac (.B (.W 4811263
  [3] (.B (.W mdj [5, 47] .L) (.W mdj laf .L))) (.W 4811263 [3] (.B (.W mdj laf
  .L) (.W mdj laf .L))))))))))) (.W 40047 laa (.W 80093 lab (.W mbo lbn (.B (.W
  mdi lbq (.W 524285 lad .L)) (.W mdi [3] .L)))))))) (.W 18793 [3] (.B (.W 20023 []
  (.B (.J 76919 (.W mbo [3] (.B (.J 186173 (.W 372345 [3, 11, 23] (.W mal [3] (.B (.W maj
  [5, 13] (.B (.W mbk lab (.W mam [7, 97] (.B (.W maa [7] (.B (.W mab laa (.W
  mbs lag .L)) (.W mab lab .L))) (.W maa [7] (.B (.W mab lac .L) (.W
  mab [3] .L)))))) (.W mbk [3] (.W mam [3, 7, 97] (.B (.W maa [7] (.B (.W mab
  laa .L) (.W mab lab .L))) (.W maa [7] (.B (.W mab laa .L) (.W mab lab
  .L)))))))) (.W maq lbe (.W mdg [3] (.W mam [7, 97] (.B (.W maa [7] .L) (.W
  maa [7] .L))))))))) (.W 150343 [] (.B (.J 157497 (.W mcp [] (.B (.J 9390821 (.W 18781641 lab
  (.W 37563281 [3, 7, 31, 79] (.W 75126561 lal (.W 150253121 [3, 5, 7, 5779] .L))))) (.W mee
  laz (.W mal [3] (.B (.W maj lab (.B (.W 1202743 [3] (.B (.W mdw laa (.W
  mam [] (.B (.W mbh laa (.W 9621943 laj .L)) (.W mbh lac (.W 9621943
  laj .L))))) (.W mdw laa (.W mam [3] (.B (.W mbh laa .L) (.W mbh
  laa .L)))))) (.W 1202743 [3] (.B (.W mdw laa (.W mam [] (.B (.W mbh laa
  .L) (.W mbh laa .L)))) (.W mdw lac (.W mam [3] (.B (.W mbh laa .L) (.W
  mbh laa .L)))))))) (.W maq lab (.W 1202743 [3] (.B (.W mdw laa .L) (.W
  mdw lac .L)))))))))) (.W mcp [] (.B (.W mee laz (.W mal [3] (.B (.W maj
  lab (.B (.W mai [3] (.B (.W mac leg (.W mdy lac .L)) (.W mac
  leg (.W mdy lac .L)))) (.W mai [3] (.B (.W mac leg (.W mdy
  laa .L)) (.W mac [3, 7, 97] (.W mdy laa .L)))))) (.W maq lab (.W mai [3]
  (.B (.W mac leg .L) (.W mac [3, 7, 97] .L))))))) (.W mee lcw (.W mal [3]
  (.B (.W maj [5] (.B (.W mbk lab .L) (.W mbk [3] .L))) (.W maq lab .L)))))))))))
  (.W 40047 laa (.W 80093 lab (.W mbo lab (.B (.W 150343 [] (.B (.W 300687 [3, 5, 11, 23]
  .L) (.W 300687 [3, 11, 23] .L))) (.W 150343 [] (.B (.W 300687 laz .L) (.W 300687 lcw
  .L))))))))) (.W 20023 [] (.B (.W 40047 laa (.W 80093 lab (.W mbo [3] (.B (.W mcp [3] (.B
  (.W mee [3, 5, 11, 13, 23] .L) (.W mee [3, 11, 13, 23] .L))) (.W mcp [3] .L))))) (.W 40047
  lac (.W 80093 lab (.W mbo lab .L))))))))) (.W 15583 [3] (.B (.W 20023 las (.B (.W
  mei laa (.B (.W 75181 lab (.B (.W mbo lac (.B (.W mcp [53] (.B (.W mee
  lbo .L) (.W mee lbq .L))) (.W mcp [53] .L))) (.W mbo lac .L))) (.W meu
  laa (.W mbo laa .L)))) (.W mei laa (.B (.W 75181 [3] (.B (.W mbo lbn .L)
  (.W mbo lbn .L))) (.W meu lac (.W mbo laa .L)))))) (.W 20023 las (.B (.W
  36037 lac (.B (.W 72073 laa .L) (.W mei [] (.B (.W 75181 lab .L) (.W meu laa
  .L))))) (.W 36037 lac (.B (.W 72073 lac .L) (.W mei [] (.B (.W 75181 lab .L) (.W meu
  laa .L)))))))))))))) (.W 5007 lay (.W 8191 [3] (.B (.W 9397 [] (.B (.W 15583 [5] (.B (.W
  16381 [] (.B (.W 18793 [3] (.B (.W mdn lfh (.W 40063 [] (.B (.W mev lab .L) (.W mev
  [3] .L)))) (.W mdn lfh (.W 40063 [3] (.B (.W mev lab .L) (.W mev lab .L))))))
  (.W 18793 [3] (.B (.W mdn laa (.W 40063 [] (.B (.W mev laa .L) (.W mev lac .L))))
  (.W mdn laa .L))))) (.W 16381 [] (.B (.W 18793 [3] (.B (.W mdn lfh (.W 40063 []
  (.B (.W mev lab .L) (.W mev lab .L)))) (.W mdn [3, 7, 181] .L))) (.W 18793 [3] (.B (.W
  mdn laa .L) (.W mdn lac .L))))))) (.W 15583 lab (.B (.W 16381 [5] (.B (.W 32763
  [3, 5, 19, 181] (.W mei [7] .L)) (.W 32763 las .L))) (.W 16381 [5] (.B (.W 32763 [3, 19, 181]
  .L) (.W 32763 lew .L))))))) (.W 9397 [] (.B (.W 15583 [5] (.B (.W 18793 [3] (.B (.W mdn laa
  .L) (.W mdn laa .L))) (.W 18793 [3] (.B (.W mdn laa .L) (.W mdn lac .L))))) (.W
  15583 lab (.B (.W 31167 las .L) (.W 31167 las .L))))))))))) (.W 975 laa (.W 1949
  laa (.W 1951 [] (.B (.W 2503 lcw (.B (.W 5007 [3, 5, 17, 47] (.W 8191 [3] .L)) (.W 5007
  [3, 5, 17, 47] (.W 8191 [3] .L)))) (.W 2503 lcw (.B (.W 4513 lbj (.B (.W 8191 lab .L) (.W
  8191 [3, 5, 37] .L))) (.W 4513 lbj .L)))))))))) (.W 487 [] (.B (.W 975 lac (.W 1949 laa
  (.W 3897 laz .L))) (.W 975 lac (.W 1949 laa (.W 1951 [] (.B (.W 3903 [3, 23, 47] .L)
  (.W 3903 lcw .L)))))))))) (.W 315 lbo (.W 487 [3] (.B (.W 631 lac (.B (.W 1263
  lad (.W 2525 lcw .L)) (.W 1263 laa .L))) (.W 631 lac (.B (.W 1263 lad
  .L) (.W 1263 laa .L)))))))) (.W 157 [3] (.B (.W 313 lab (.B (.W 487 [] (.B (.W 975 laa
  (.W 1949 lac .L)) (.W 975 laa .L))) (.W 487 [] (.B (.W 975 lac .L) (.W 975 lac .L)))))
  (.W 315 lab (.W 487 [3] (.B (.W 631 lac .L) (.W 631 lac .L)))))))))) (.W 73 [3] (.B (.W 127
  [3] (.B (.W 157 [5] (.B (.W 313 ldr (.B (.W 627 laq (.W 991 [] (.B (.W 1983 laa
  (.W 2503 laz (.B (.W 5007 lay .L) (.W 5007 lbj .L)))) (.W 1983 lab (.W 2503
  laz .L))))) (.W 627 lap (.W 991 [3] (.B (.W 1983 laa .L) (.W 1983 lab .L))))))
  (.W 315 ldr (.W 629 lap (.W 631 [] (.B (.W 991 [] .L) (.W 991 [] .L))))))) (.W 157 [5]
  (.B (.W 313 lcc (.B (.W 627 laq (.W 991 [] .L)) (.W 627 lap .L))) (.W 315 lcc
  (.W 629 lap .L)))))) (.W 127 [3] (.B (.W 157 [3] (.B (.W 313 lcl (.B (.W 627
  laa (.W 991 [] .L)) (.W 627 lac .L))) (.W 315 lcl (.W 629 lac .L)))) (.W 157 [3]
  (.B (.W 313 lbe (.B (.W 627 laa .L) (.W 627 lac .L))) (.W 315 lbe .L)))))))))
  (.W 61 [] (.B (.W 123 lbq (.W 127 [] (.B (.W 151 [] (.B (.W 157 [] (.B (.W 313 lap (.B (.W
  487 [] (.B (.W 975 laa .L) (.W 975 laa .L))) (.W 487 [] .L))) (.W 315 lap (.W 487
  [3] .L)))) (.W 157 [] (.B (.W 313 lbq (.B (.W 487 [] .L) (.W 487 [] .L))) (.W 315 lbq .L)))))
  (.W 151 [] (.B (.W 157 [] (.B (.W 313 lac .L) (.W 315 lac .L))) (.W 157 [] (.B (.W 313 [3] .L)
  (.W 315 [3] .L)))))))) (.W 123 [3] (.W 127 [3] (.B (.W 151 [] (.B (.W 157 [] (.B (.W 313 lco
  .L) (.W 315 lco .L))) (.W 157 [] (.B (.W 313 ldr .L) (.W 315 ldr .L))))) (.W
  151 [] (.B (.W 157 [] (.B (.W 313 lat .L) (.W 315 lat .L))) (.W 157 [] (.B (.W 313
  lcc .L) (.W 315 lcc .L)))))))))))) (.W 37 [] (.B (.W 73 [3] (.B (.W 127 [] (.B (.W 157 [5] (.B
  (.W 313 lbq .L) (.W 315 lbq .L))) (.W 157 [5] .L))) (.W 127 [] .L))) (.W 75 [3] (.W 127 [3]
  .L))))))))
)
set_option maxHeartbeats 8000000 in
theorem tree_ok : chk tree [3, 7, 13, 19, 79] 2 = true := by decide +kernel


theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2.H2 := by
  refine ⟨0, fun m P hP h5P h19m h3P h7P h13P h19P h79P _ E => ?_⟩
  by_cases hm0 : m = 0
  · omega
  exfalso
  have hm64 : 64 ≤ m := by
    have hle : 2 ^ 19 ≤ m := Nat.le_of_dvd (by omega) h19m
    norm_num at hle
    omega
  obtain ⟨h3big, hc13⟩ := core25_even_data_19 hP E h19m (by omega)
  have hno5 : ∀ p ∈ P, p ≠ 19 → p ≠ 79 → ¬ 5 ∣ p + 1 := fun p hp hp19 hp79 hd5 => by
    have hsub : ({p, 19, 79} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hprod : ∏ q ∈ ({p, 19, 79} : Finset ℕ), (q + 1) = (p + 1) * (19 + 1) * (79 + 1) := by
      rw [Finset.prod_insert (by simp [hp19, hp79]), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    apply ledger5 hP h5P E hsub
    rw [hprod, show (5 : ℕ) ^ 3 = 5 * 5 * 5 by norm_num]
    exact mul_dvd_mul (mul_dvd_mul hd5 (by norm_num)) (by norm_num)
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP (hK5 2) E
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have e1 : (1 + 5 ^ 2 : ℕ) = 26 := by norm_num
  have e2 : (5 ^ 2 : ℕ) = 25 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by rw [e1, e2] at E; exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc13 := hc13
      h3big := h3big
      hno5 := hno5
      hm := hm64 }
  refine sound C tree [3, 7, 13, 19, 79] 2 tree_ok
    ⟨fun x hx => ?_, by decide, by decide, by decide, fun p hp hp2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have := (hP p hp).1.two_le
    omega

end OMA.P_Erdos1052_z5_e2_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2.H2 :=
  OMA.P_Erdos1052_z5_e2_R2_H2.step_proof
