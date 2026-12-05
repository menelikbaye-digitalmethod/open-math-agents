import OMAReductions.R_oeis_a245615_R1

/-!
# OEIS A245615 initial segment (5 <= n <= 2000)

Bounds `Nat.nth Nat.Prime 1999 < 17408` and verifies `0 <= rareSum (11 * M)` for `M < 17408`.
-/

namespace A245615H1

open OMA.S_oeis_a245615 Finset

def ps : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

def nd (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: l => if m ≤ p then true else if m % p == 0 then false else nd m l

def ip (m : ℕ) : Bool := if m < 3 then false else nd m ps

lemma nd_ok {m : ℕ} {l : List ℕ} (h : nd m l = true) (hs : l.Pairwise (· ≤ ·)) :
    ∀ p ∈ l, p < m → m % p ≠ 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [nd] at h
    split_ifs at h with hle hmod
    · intro p hp hpm
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · have := (List.pairwise_cons.mp hs).1 p hp; omega
    · intro p hp hpm
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa using hmod
      · exact ih h (List.pairwise_cons.mp hs).2 p hp hpm

lemma ps_s : ps.Pairwise (· ≤ ·) := by decide
lemma mem_ps : ∀ p : Fin 132, p.val.Prime → p.val ≠ 2 → p.val ∈ ps := by decide

lemma ip_ok {k : ℕ} (hk : 2 * k + 1 < 17408) (h : ip (2 * k + 1) = true) : (2 * k + 1).Prime := by
  simp only [ip] at h; split_ifs at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : 2 * k + 1 ≠ 1)
  have := Nat.minFac_sq_le_self (by omega) hnp
  have := hp.two_le
  have h2 : (2 * k + 1).minFac ≠ 2 := fun he => by
    have hd := Nat.minFac_dvd (2 * k + 1); rw [he] at hd; omega
  have hlt : (2 * k + 1).minFac < 2 * k + 1 := by nlinarith
  have hle : (2 * k + 1).minFac < 132 := by nlinarith
  exact nd_ok h ps_s _ (mem_ps ⟨(2 * k + 1).minFac, hle⟩ hp h2) hlt
    (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd _))

def cp : ℕ → ℕ → ℕ
  | 0, a => if ip (2 * a + 1) then 1 else 0
  | d + 1, a => cp d a + cp d (a + 2 ^ d)

lemma cp_eq (d a : ℕ) : cp d a = ∑ i ∈ range (2 ^ d), if ip (2 * (a + i) + 1) then 1 else 0 := by
  induction d generalizing a with
  | zero => simp only [cp, pow_zero, sum_range_one, Nat.add_zero]
  | succ d ih =>
    simp only [cp, ih, pow_succ, mul_two, sum_range_add]
    congr 1; exact sum_congr rfl fun _ _ => by rw [Nat.add_assoc]

lemma cp_val : 1999 ≤ cp 13 0 + cp 9 8192 := by decide +kernel

lemma inf_p : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n =>
    let ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (n + 1); ⟨p, h2, by omega⟩

lemma nth_lt : Nat.nth Nat.Prime 1999 < 17408 := by
  have hs : cp 13 0 + cp 9 8192 = ∑ i ∈ range 8704, if ip (2 * i + 1) then 1 else 0 := by
    rw [cp_eq, cp_eq, show (8704 : ℕ) = 8192 + 2 ^ 9 by norm_num, sum_range_add,
      show (2 ^ 13 : ℕ) = 8192 by norm_num]
    simp only [Nat.zero_add]
  let S := ((range 8704).filter (fun i => ip (2 * i + 1) = true)).image (fun i => 2 * i + 1)
  have hSc : 1999 ≤ S.card := by
    rw [card_image_of_injective _ (fun _ _ h => by omega), card_filter]; exact cp_val.trans_eq hs
  have h2n : 2 ∉ S := by simp only [S, mem_image]; rintro ⟨_, _, hi⟩; omega
  have hcnt : 2000 ≤ Nat.count Nat.Prime 17408 := by
    rw [Nat.count_eq_card_filter_range]
    refine (Nat.add_le_add_right hSc 1).trans ?_
    rw [← card_insert_of_notMem h2n]
    refine card_le_card fun m hm => ?_
    simp only [mem_insert, S, mem_image, mem_filter, mem_range] at hm ⊢
    rcases hm with rfl | ⟨_, ⟨_, hf⟩, rfl⟩
    · exact ⟨by decide, Nat.prime_two⟩
    · exact ⟨by omega, ip_ok (by omega) hf⟩
  by_contra hge; push Not at hge
  have hle := Nat.count_monotone Nat.Prime hge
  rw [Nat.count_nth_of_infinite inf_p] at hle; omega

def bp : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n => if n == 0 then false else xor (n % 2 == 1) (bp k (n / 2))

lemma bp_eq (k n : ℕ) (hn : n < 2 ^ k) : bp k n = decide ((Nat.digits 2 n).sum % 2 = 1) := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [bp]
  | succ k ih =>
    unfold bp; by_cases h0 : n = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h0), List.sum_cons,
        ih (n / 2) (by rw [pow_succ'] at hn; omega)]
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h1 | h1 <;>
        rcases (by omega : (Nat.digits 2 (n / 2)).sum % 2 = 0 ∨
          (Nat.digits 2 (n / 2)).sum % 2 = 1) with h2 | h2 <;> simp [h1, h2, Nat.add_mod]

lemma sign_eq {j : ℕ} (hj : j < 2 ^ 18) :
    (-1 : ℤ) ^ ((Nat.digits 2 j).sum + 1) = if bp 18 j then 1 else -1 := by
  rw [bp_eq 18 j hj]
  rcases (by omega : (Nat.digits 2 j).sum % 2 = 0 ∨ (Nat.digits 2 j).sum % 2 = 1) with h | h
  · simp only [h, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Odd.neg_one_pow ⟨(Nat.digits 2 j).sum / 2, by omega⟩
  · simp only [h, decide_true, ↓reduceIte]
    exact Even.neg_one_pow ⟨(Nat.digits 2 j).sum / 2 + 1, by omega⟩

def tn (m : ℕ) : ℕ :=
  if m % 2 == 0 then 0 else if m % 3 == 0 then 0 else if m % 5 == 0 then 0
  else if m % 7 == 0 then 0 else if bp 18 (11 * m) then 2 else 1

def ti (m : ℕ) : ℤ := match tn m with | 2 => 1 | 1 => -1 | _ => 0

lemma mf11 {m : ℕ} (hm : 1 < m) :
    (11 * m).minFac = 11 ↔ m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ m % 7 ≠ 0 := by
  constructor
  · intro h
    have f : ∀ p, 2 ≤ p → m % p = 0 → (11 * m).minFac ≤ p := fun p hp hd =>
      Nat.minFac_le_of_dvd hp (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) 11)
    exact ⟨fun d => by have := f 2 (by decide) d; omega,
      fun d => by have := f 3 (by decide) d; omega,
      fun d => by have := f 5 (by decide) d; omega,
      fun d => by have := f 7 (by decide) d; omega⟩
  · rintro ⟨h2, h3, h5, h7⟩
    have hp := Nat.minFac_prime (by omega : 11 * m ≠ 1)
    have := Nat.minFac_le_of_dvd (by decide) (dvd_mul_right 11 m)
    have hd := Nat.minFac_dvd (11 * m); have := hp.two_le
    interval_cases h : (11 * m).minFac <;>
      first | rfl | exact absurd hp (by decide) |
        (have : _ ∣ m := (Nat.Prime.dvd_mul hp).mp hd |>.resolve_left (by decide);
         have := Nat.mod_eq_zero_of_dvd this; omega)

lemma ti_eq {m : ℕ} (hm : 1 < m) (hM : m ≤ 17408) :
    (if (11 * m).minFac = 11 then (-1 : ℤ) ^ ((Nat.digits 2 (11 * m)).sum + 1) else 0) = ti m := by
  rw [sign_eq (by omega)]; unfold ti tn
  by_cases h2 : m % 2 = 0
  · simp [h2]; exact fun h => absurd h2 ((mf11 hm).mp h).1
  · by_cases h3 : m % 3 = 0
    · simp [h2, h3]; exact fun h => absurd h3 ((mf11 hm).mp h).2.1
    · by_cases h5 : m % 5 = 0
      · simp [h2, h3, h5]; exact fun h => absurd h5 ((mf11 hm).mp h).2.2.1
      · by_cases h7 : m % 7 = 0
        · simp [h2, h3, h5, h7]; exact fun h => absurd h7 ((mf11 hm).mp h).2.2.2
        · cases bp 18 (11 * m) <;> simp [h2, h3, h5, h7, (mf11 hm).mpr ⟨h2, h3, h5, h7⟩]

lemma sum_eq {M : ℕ} (hM : M ≤ 17408) : rareSum (11 * M) = ∑ i ∈ range (M - 1), ti (2 + i) := by
  unfold rareSum
  have hb : ∑ j ∈ (Ioc 11 (11 * M)).filter (·.minFac = 11), (-1 : ℤ) ^ ((Nat.digits 2 j).sum + 1) =
      ∑ m ∈ (Ioc 1 M).filter (fun m => (11 * m).minFac = 11),
        (-1 : ℤ) ^ ((Nat.digits 2 (11 * m)).sum + 1) := by
    symm; refine sum_nbij' (11 * ·) (· / 11) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro m hm; simp only [mem_filter, mem_Ioc] at hm ⊢; exact ⟨⟨by omega, by omega⟩, hm.2⟩
    · intro j hj; simp only [mem_filter, mem_Ioc] at hj ⊢
      have hm := Nat.mul_div_cancel' (hj.2 ▸ Nat.minFac_dvd j)
      exact ⟨⟨by omega, by omega⟩, by rw [hm]; exact hj.2⟩
    · intro m _; exact Nat.mul_div_cancel_left m (by decide)
    · intro j hj; simp only [mem_filter] at hj; exact Nat.mul_div_cancel' (hj.2 ▸ Nat.minFac_dvd j)
  rw [hb, sum_filter, sum_congr rfl fun m hm => ti_eq (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans hM)]
  refine sum_nbij' (· - 2) (2 + ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp only [mem_Ioc, mem_range] at hx ⊢ <;> first | omega | (congr 1; omega)

def st : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a => match tn a with | 2 => (1, 0, 0) | 1 => (0, 1, 1) | _ => (0, 0, 0)
  | d + 1, a =>
    let (p1, n1, d1) := st d a; let (p2, n2, d2) := st d (a + 2 ^ d)
    (p1 + p2, n1 + n2, max d1 (d2 + n1 - p1))

lemma st_spec (d a : ℕ) :
    ((st d a).1 : ℤ) - ((st d a).2.1 : ℤ) = ∑ i ∈ range (2 ^ d), ti (a + i) ∧
    ∀ k ≤ 2 ^ d, -((st d a).2.2 : ℤ) ≤ ∑ i ∈ range k, ti (a + i) := by
  induction d generalizing a with
  | zero =>
    simp only [st, pow_zero, sum_range_one, Nat.add_zero]; unfold ti
    rcases h : tn a with _ | _ | _ | _ <;>
      refine ⟨by simp, fun k hk => by interval_cases k <;> simp [h]⟩
  | succ d ih =>
    simp only [st]
    obtain ⟨hs1, hm1⟩ := ih a; obtain ⟨hs2, hm2⟩ := ih (a + 2 ^ d)
    set p1 := (st d a).1; set n1 := (st d a).2.1; set d1 := (st d a).2.2
    set d2 := (st d (a + 2 ^ d)).2.2
    constructor
    · rw [pow_succ, mul_two, sum_range_add, ← hs1]
      simp_rw [← Nat.add_assoc]; rw [← hs2]; push_cast; ring
    · intro k hk
      by_cases hle : k ≤ 2 ^ d
      · have := hm1 k hle; have := le_max_left d1 (d2 + n1 - p1); omega
      · rw [show k = 2 ^ d + (k - 2 ^ d) by omega, sum_range_add, ← hs1]
        simp_rw [← Nat.add_assoc]
        have := hm2 (k - 2 ^ d) (by rw [pow_succ, mul_two] at hk; omega)
        have := le_max_right d1 (d2 + n1 - p1); omega

lemma st_b1 : st 12 2 = (518, 418, 0) := by decide +kernel
lemma st_b2 : st 12 4098 = (482, 454, 0) := by decide +kernel
lemma st_b3 : st 12 8194 = (503, 434, 12) := by decide +kernel
lemma st_b4 : st 12 12290 = (505, 430, 0) := by decide +kernel
lemma st_b5 : st 10 16386 = (128, 106, 0) := by decide +kernel

lemma st_step (d a : ℕ) :
    st (d + 1) a = let p1 := st d a; let p2 := st d (a + 2 ^ d)
      (p1.1 + p2.1, p1.2.1 + p2.2.1, max p1.2.2 (p2.2.2 + p1.2.1 - p1.1)) := rfl

lemma st_blk1 : st 14 2 = (2008, 1736, 0) := by
  have h1 : st 13 2 = (1000, 872, 0) := by
    rw [st_step 12 2, show 2 + 2 ^ 12 = 4098 by norm_num, st_b1, st_b2]; rfl
  have h2 : st 13 8194 = (1008, 864, 12) := by
    rw [st_step 12 8194, show 8194 + 2 ^ 12 = 12290 by norm_num, st_b3, st_b4]; rfl
  rw [st_step 13 2, show 2 + 2 ^ 13 = 8194 by norm_num, h1, h2]; rfl

theorem main_proof : OMA.R_oeis_a245615_R1.H1 := by
  intro n _ hn2000; unfold OMA.S_oeis_a245615.a
  have hMlt : Nat.nth Nat.Prime (n - 1) < 17408 :=
    lt_of_le_of_lt (Nat.nth_monotone inf_p (by omega)) nth_lt
  rw [sum_eq hMlt.le]; set K := Nat.nth Nat.Prime (n - 1) - 1
  obtain ⟨hs1, hm1⟩ := st_spec 14 2; obtain ⟨_, hm2⟩ := st_spec 10 16386
  rw [st_blk1] at hs1 hm1; rw [st_b5] at hm2; simp only at hs1 hm1 hm2
  by_cases hK : K ≤ 2 ^ 14
  · have := hm1 K hK; omega
  · rw [show K = 2 ^ 14 + (K - 2 ^ 14) by omega, sum_range_add, ← hs1]
    have hsh : ∑ i ∈ range (K - 2 ^ 14), ti (2 + (2 ^ 14 + i)) =
        ∑ i ∈ range (K - 2 ^ 14), ti (16386 + i) := sum_congr rfl fun _ _ => by congr 1; omega
    rw [hsh]; have := hm2 (K - 2 ^ 14) (by omega); omega

end A245615H1

theorem OMA.solution : OMA.R_oeis_a245615_R1.H1 := A245615H1.main_proof
