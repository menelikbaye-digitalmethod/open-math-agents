import OMAStatements.S_oeis_a083470

/-!
# Disproof of OEIS A083470 Hasler Conjecture

M. F. Hasler conjectured (OEIS A083470, Mar 20 2011) that for every `n ≥ 3`, the
smallest prime `a(n)` which is the base-10 concatenation of `n` distinct primes
in strictly increasing order begins with the concatenation of the first `n - 2` primes.
(Note: Sean A. Irvine later added a Jan 28 2026 OEIS comment giving a counterexample
at `n = 23`.)

We refute the formalized conjecture cleanly at `n = 24`:
1. Since `π(100) = 25`, any concatenation of `24` primes of total length `≤ 44`
   digits must consist of `24` of the `25` primes `< 100`, hence equals `P25.eraseIdx i`
   for some `i : Fin 25`.
2. Dropping `59` (`i = 16`) gives the `44`-digit prime
   `W = 23571113171923293137414347536167717379838997`, certified via a 4-step
   Pocklington primality chain, so `a(24) ≤ W < 10 ^ 44`.
3. Every `i < 22` fails the prefix condition, while `i = 22, 23, 24` produce
   composites divisible by `241`, `7`, and `3` respectively.
-/

open OMA.S_oeis_a083470

private def step8 (m r b : ℕ) : ℕ :=
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  (r * 2 ^ b) % m

private lemma step8_lt (m r b : ℕ) (hm : 0 < m) : step8 m r b < m := by
  unfold step8; exact Nat.mod_lt _ hm

private lemma step8_modEq (m r x b : ℕ) (h : r ≡ x [MOD m]) :
    step8 m r b ≡ x ^ 256 * 2 ^ b [MOD m] := by
  unfold step8
  have sq_mod : ∀ a u : ℕ, a ≡ u [MOD m] → (a * a) % m ≡ u ^ 2 [MOD m] := fun a u hu => by
    have : (a * a) % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    exact this.trans (by simpa [sq] using hu.mul hu)
  have h1 := sq_mod _ _ h
  have h2 := sq_mod _ _ h1
  have h3 := sq_mod _ _ h2
  have h4 := sq_mod _ _ h3
  have h5 := sq_mod _ _ h4
  have h6 := sq_mod _ _ h5
  have h7 := sq_mod _ _ h6
  have h8 := sq_mod _ _ h7
  have hpow : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 256 := by ring
  rw [hpow] at h8
  exact (Nat.mod_modEq _ _).trans (h8.mul_right (2 ^ b))

private def pow2Mod8 (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e < 256 then (2 ^ e) % m
    else step8 m (pow2Mod8 m fuel (e / 256)) (e % 256)

private lemma pow2Mod8_eq (m : ℕ) (hm : 1 < m) :
    ∀ fuel e, e < 256 ^ fuel → pow2Mod8 m fuel e = 2 ^ e % m
  | 0, e, he => by
    have : e = 0 := by simp at he; omega
    subst this; simp [pow2Mod8]
  | fuel + 1, e, he => by
    unfold pow2Mod8
    split_ifs with hlt
    · rfl
    · have hdiv : e / 256 < 256 ^ fuel := by
        have : 256 ^ (fuel + 1) = 256 * 256 ^ fuel := by ring
        omega
      have ih : pow2Mod8 m fuel (e / 256) ≡ 2 ^ (e / 256) [MOD m] := by
        rw [pow2Mod8_eq m hm fuel (e / 256) hdiv]
        exact Nat.mod_modEq _ m
      have hmod := step8_modEq m _ (2 ^ (e / 256)) (e % 256) ih
      have heq : (2 ^ (e / 256)) ^ 256 * 2 ^ (e % 256) = 2 ^ e := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [heq] at hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (step8_lt m _ _ (by omega))] at hmod
      exact hmod

private lemma dvd_sub_one_of_powMod {p q M a x inv r : ℕ}
    (hp1 : 1 < p) (hr : r.Prime) (hrp : r ∣ p) (hq : q.Prime)
    (h1 : a ^ (q * M) % p = 1)
    (h2 : a ^ M % p = x) (hx : 1 ≤ x)
    (hinv : (x - 1) * inv % p = 1) :
    q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  set b : ZMod r := (a : ZMod r) ^ M
  have hbq : b ^ q = 1 := by
    have hmodp : a ^ (q * M) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hp1]
    have hmodr : a ^ (q * M) ≡ 1 [MOD r] := hmodp.of_dvd hrp
    have hcast : ((a ^ (q * M) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodr
    dsimp [b]
    rw [← pow_mul, mul_comm M q]
    simpa using hcast
  have hbx : b = (x : ZMod r) := by
    have hxp : x < p := h2 ▸ Nat.mod_lt _ (by omega)
    have hmodp : a ^ M ≡ x [MOD p] := by
      rw [Nat.ModEq, h2, Nat.mod_eq_of_lt hxp]
    have hmodr : a ^ M ≡ x [MOD r] := hmodp.of_dvd hrp
    have hcast : ((a ^ M : ℕ) : ZMod r) = ((x : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodr
    simpa [b] using hcast
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    have hxr : ((x : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa [← hbx] using hb1
    have hmodr : x ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hxr
    have hdvd : r ∣ x - 1 := (Nat.modEq_iff_dvd' hx).mp hmodr.symm
    have hmul : r ∣ (x - 1) * inv := dvd_mul_of_dvd_left hdvd inv
    have hinv_p : (x - 1) * inv ≡ 1 [MOD p] := by
      rw [Nat.ModEq, hinv, Nat.mod_eq_of_lt hp1]
    have hinv_r : (x - 1) * inv ≡ 1 [MOD r] := hinv_p.of_dvd hrp
    rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hmul, Nat.mod_eq_of_lt hr.one_lt] at hinv_r
    exact one_ne_zero hinv_r.symm
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow hq.ne_zero] at hbq
    exact zero_ne_one hbq
  have hord_dvd : orderOf b ∣ q := orderOf_dvd_of_pow_eq_one hbq
  have hord_eq : orderOf b = q := by
    rcases hq.eq_one_or_self_of_dvd (orderOf b) hord_dvd with h1' | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1') hb_ne1
    · exact hq'
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne0)

private lemma prime_of_pocklington_one {p q M x inv : ℕ}
    (hp1 : 1 < p) (_hp_sub : p - 1 = q * M) (hsq : p < q * q) (hq : q.Prime)
    (h1 : pow2Mod8 p 20 (q * M) = 1) (h1b : q * M < 256 ^ 20)
    (h2 : pow2Mod8 p 20 M = x) (h2b : M < 256 ^ 20) (hx : 1 ≤ x)
    (hinv : (x - 1) * inv % p = 1) :
    Nat.Prime p := by
  by_contra hnp
  set r := p.minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  rw [pow2Mod8_eq p hp1 20 (q * M) h1b] at h1
  rw [pow2Mod8_eq p hp1 20 M h2b] at h2
  have hdvd : q ∣ r - 1 := dvd_sub_one_of_powMod hp1 hr hrp hq h1 h2 hx hinv
  have hle : q ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hdvd
  have hlt : q < r := by have := hr.one_lt; omega
  have hqq : q * q < r * r := Nat.mul_lt_mul'' hlt hlt
  omega

private lemma prime_of_pocklington_two {p q1 q2 R x1 inv1 x2 inv2 : ℕ}
    (hp1 : 1 < p) (_hp_sub : p - 1 = q1 * (q2 * R)) (hsq : p < (q1 * q2) * (q1 * q2))
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (h1 : pow2Mod8 p 20 (q1 * (q2 * R)) = 1) (h1b : q1 * (q2 * R) < 256 ^ 20)
    (h2a : pow2Mod8 p 20 (q2 * R) = x1) (h2ab : q2 * R < 256 ^ 20)
    (hx1 : 1 ≤ x1) (hinv1 : (x1 - 1) * inv1 % p = 1)
    (h2b : pow2Mod8 p 20 (q1 * R) = x2) (h2bb : q1 * R < 256 ^ 20)
    (hx2 : 1 ≤ x2) (hinv2 : (x2 - 1) * inv2 % p = 1) :
    Nat.Prime p := by
  by_contra hnp
  set r := p.minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  rw [pow2Mod8_eq p hp1 20 (q1 * (q2 * R)) h1b] at h1
  rw [pow2Mod8_eq p hp1 20 (q2 * R) h2ab] at h2a
  rw [pow2Mod8_eq p hp1 20 (q1 * R) h2bb] at h2b
  have h1' : 2 ^ (q2 * (q1 * R)) % p = 1 := by
    have hexp : q2 * (q1 * R) = q1 * (q2 * R) := by ring
    rwa [hexp]
  have hd1 : q1 ∣ r - 1 := dvd_sub_one_of_powMod hp1 hr hrp hq1 h1 h2a hx1 hinv1
  have hd2 : q2 ∣ r - 1 := dvd_sub_one_of_powMod hp1 hr hrp hq2 h1' h2b hx2 hinv2
  have hcop : Nat.Coprime q1 q2 := by
    rw [hq1.coprime_iff_not_dvd]
    intro hd
    rcases hq2.eq_one_or_self_of_dvd q1 hd with h | h
    · exact hq1.ne_one h
    · exact hne h
  have hmul : q1 * q2 ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hle : q1 * q2 ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hmul
  have hlt : q1 * q2 < r := by have := hr.one_lt; omega
  have hqq : (q1 * q2) * (q1 * q2) < r * r := Nat.mul_lt_mul'' hlt hlt
  omega

private lemma prime_1291 : Nat.Prime 1291 := by norm_num

private lemma prime_64007 : Nat.Prime 64007 := by norm_num

private lemma prime_p1 : Nat.Prime 1066367 :=
  prime_of_pocklington_one (q := 1291) (M := 826) (x := 890529) (inv := 552708)
    (by decide) (by decide) (by decide) prime_1291
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_p2 : Nat.Prime 2682979373 :=
  prime_of_pocklington_one (q := 1066367) (M := 2516) (x := 634349893) (inv := 632397091)
    (by decide) (by decide) (by decide) prime_p1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private lemma prime_p3 : Nat.Prime 85414043223613036236379 :=
  prime_of_pocklington_two (q1 := 2682979373) (q2 := 64007) (R := 497375598)
    (x1 := 65755842702386586451869) (inv1 := 82828553817903570584610)
    (x2 := 33024527975608593229392) (inv2 := 61706261044650336405274)
    (by decide) (by decide) (by decide) prime_p2 prime_64007 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private abbrev W : ℕ := 23571113171923293137414347536167717379838997

set_option maxRecDepth 20000 in
private lemma prime_W : Nat.Prime W :=
  prime_of_pocklington_one
    (q := 85414043223613036236379) (M := 275962971454405632124)
    (x := 1828524270620374319499918305942770982603793)
    (inv := 9288815372200347304769882543242486771736334)
    (by decide) (by decide) (by decide) prime_p3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def P25 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def P22 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private lemma getLast_append_right {α : Type*} :
    ∀ (l1 l2 : List α) (hl2 : l2 ≠ []) (h : l1 ++ l2 ≠ []),
      (l1 ++ l2).getLast h = l2.getLast hl2
  | [], _, _, _ => rfl
  | head :: l1, l2, hl2, h => by
    have hne : l1 ++ l2 ≠ [] := List.append_ne_nil_of_right_ne_nil l1 hl2
    have hcons : head :: (l1 ++ l2) ≠ [] := List.cons_ne_nil head _
    have h1 : (head :: l1 ++ l2).getLast h = (head :: (l1 ++ l2)).getLast hcons := rfl
    rw [h1, List.getLast_cons hne]
    exact getLast_append_right l1 l2 hl2 hne

private lemma digits_concat_step (acc x : ℕ) :
    Nat.digits 10 (acc * 10 ^ (Nat.digits 10 x).length + x) = Nat.digits 10 x ++ Nat.digits 10 acc := by
  by_cases hacc : acc = 0
  · subst hacc; simp
  · have hne_acc : Nat.digits 10 acc ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hacc
    set D : List ℕ := Nat.digits 10 x ++ Nat.digits 10 acc
    have hne_D : D ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_acc
    have hlt : ∀ d ∈ D, d < 10 := by
      intro d hd
      rcases List.mem_append.mp hd with hd | hd <;> exact Nat.digits_lt_base (by decide) hd
    have hlast : ∀ h : D ≠ [], D.getLast h ≠ 0 := by
      intro h
      rw [getLast_append_right _ _ hne_acc h]
      exact Nat.getLast_digit_ne_zero 10 hacc
    have hof : Nat.ofDigits 10 D = acc * 10 ^ (Nat.digits 10 x).length + x := by
      dsimp [D]
      rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits]
      ring
    rw [← hof]
    exact Nat.digits_ofDigits 10 (by decide) D hlt hlast

private lemma digits_foldl_concatList :
    ∀ (L : List ℕ) (acc : ℕ),
      Nat.digits 10 (L.foldl (fun a x => a * 10 ^ (Nat.digits 10 x).length + x) acc) =
        (L.reverse.map (Nat.digits 10)).flatten ++ Nat.digits 10 acc
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, digits_foldl_concatList xs, digits_concat_step,
      List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.append_assoc]

private lemma reverse_map_flatten_reverse {α : Type*} :
    ∀ (L : List (List α)), L.flatten.reverse = (L.reverse.map List.reverse).flatten
  | [] => rfl
  | x :: xs => by
    simp [reverse_map_flatten_reverse xs]

private lemma digits_concatList_reverse (L : List ℕ) :
    (Nat.digits 10 (concatList L)).reverse = (L.map (fun x => (Nat.digits 10 x).reverse)).flatten := by
  have h := digits_foldl_concatList L 0
  have h0 : Nat.digits 10 0 = [] := rfl
  rw [h0, List.append_nil] at h
  change (Nat.digits 10 (L.foldl (fun a x => a * 10 ^ (Nat.digits 10 x).length + x) 0)).reverse = _
  rw [h, reverse_map_flatten_reverse]
  simp [List.map_reverse, List.map_map, Function.comp_def]

private lemma digits_concatList_length (L : List ℕ) :
    (Nat.digits 10 (concatList L)).length = (L.map (fun x => (Nat.digits 10 x).length)).sum := by
  rw [← List.length_reverse, digits_concatList_reverse]
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_digit_bound :
    ∀ L : List ℕ, (∀ q ∈ L, 0 < q) →
      2 * L.length + (L.filter (fun q => decide (100 ≤ q))).length ≤
        (L.map (fun q => (Nat.digits 10 q).length)).sum +
          (L.filter (fun q => decide (q < 10))).length
  | [], _ => by simp
  | q :: qs, hpos => by
    have ih := list_digit_bound qs (fun x hx => hpos x (List.mem_cons_of_mem q hx))
    have hq0 : 0 < q := hpos q List.mem_cons_self
    have hlt_pow : q < 10 ^ (Nat.digits 10 q).length :=
      Nat.lt_base_pow_length_digits (by decide)
    have h1 : 1 ≤ (Nat.digits 10 q).length := by
      by_contra h
      have h0 : (Nat.digits 10 q).length = 0 := by omega
      rw [h0, pow_zero] at hlt_pow
      omega
    by_cases h10 : q < 10
    · have hnot100 : ¬ (100 ≤ q) := by omega
      simp [h10, hnot100] at *
      omega
    · have h2 : 2 ≤ (Nat.digits 10 q).length := by
        by_contra h
        have h1' : (Nat.digits 10 q).length ≤ 1 := by omega
        have hpow : 10 ^ (Nat.digits 10 q).length ≤ 10 ^ 1 := Nat.pow_le_pow_right (by decide) h1'
        omega
      by_cases h100 : 100 ≤ q
      · have h3 : 3 ≤ (Nat.digits 10 q).length := by
          by_contra h
          have h2' : (Nat.digits 10 q).length ≤ 2 := by omega
          have hpow : 10 ^ (Nat.digits 10 q).length ≤ 10 ^ 2 := Nat.pow_le_pow_right (by decide) h2'
          omega
        simp [h10, h100] at *
        omega
      · simp [h10, h100] at *
        omega

private lemma prime_lt_10_fin :
    ∀ i : Fin 10, Nat.Prime i.val → i.val ∈ ([2, 3, 5, 7] : List ℕ) := by decide

private lemma prime_lt_10_mem {q : ℕ} (hq : q.Prime) (hlt : q < 10) :
    q ∈ ([2, 3, 5, 7] : List ℕ) :=
  prime_lt_10_fin ⟨q, hlt⟩ hq

private lemma prime_lt_100_fin :
    ∀ i : Fin 100, Nat.Prime i.val → i.val ∈ P25 := by decide

private lemma prime_lt_100_mem {q : ℕ} (hq : q.Prime) (hlt : q < 100) : q ∈ P25 :=
  prime_lt_100_fin ⟨q, hlt⟩ hq

private lemma filter_lt_10_card_le {L : List ℕ} (hnodup : L.Nodup) (hpr : ∀ q ∈ L, q.Prime) :
    (L.filter (fun q => decide (q < 10))).length ≤ 4 := by
  set F := L.filter (fun q => decide (q < 10))
  have hF_nodup : F.Nodup := hnodup.filter _
  have hF_sub : F.toFinset ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro q hq
    rw [List.mem_toFinset, List.mem_filter] at hq
    have hmem := prime_lt_10_mem (hpr q hq.1) (by simpa using hq.2)
    simpa using hmem
  calc
    F.length = F.toFinset.card := (List.toFinset_card_of_nodup hF_nodup).symm
    _ ≤ ({2, 3, 5, 7} : Finset ℕ).card := Finset.card_le_card hF_sub
    _ = 4 := by decide

private lemma sublist_of_pairwise_subset :
    ∀ {L M : List ℕ}, L.Pairwise (· < ·) → M.Pairwise (· < ·) → (∀ x ∈ L, x ∈ M) → L.Sublist M
  | [], _, _, _, _ => List.nil_sublist _
  | x :: xs, [], _, _, hsub => absurd (hsub x List.mem_cons_self) List.not_mem_nil
  | x :: xs, y :: ys, hL, hM, hsub => by
    have hL_tail : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    have hL_lt : ∀ z ∈ xs, x < z := (List.pairwise_cons.mp hL).1
    have hM_tail : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hM).2
    have hM_lt : ∀ w ∈ ys, y < w := (List.pairwise_cons.mp hM).1
    rcases List.mem_cons.mp (hsub x List.mem_cons_self) with hxy | hx_ys
    · subst hxy
      have hxs_sub : ∀ z ∈ xs, z ∈ ys := by
        intro z hz
        rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem x hz)) with hzx | hzys
        · exact absurd hzx (ne_of_gt (hL_lt z hz))
        · exact hzys
      exact List.Sublist.cons_cons x (sublist_of_pairwise_subset hL_tail hM_tail hxs_sub)
    · have hxs_sub : ∀ z ∈ x :: xs, z ∈ ys := by
        intro z hz
        rcases List.mem_cons.mp (hsub z hz) with hzy | hzys
        · subst hzy
          rcases List.mem_cons.mp hz with hzx | hzin
          · exact absurd hzx (ne_of_lt (hM_lt x hx_ys))
          · exact absurd (lt_trans (hM_lt x hx_ys) (hL_lt z hzin)) (lt_irrefl z)
        · exact hzys
      exact List.Sublist.cons y (sublist_of_pairwise_subset hL hM_tail hxs_sub)

private lemma exists_eraseIdx_of_sublist :
    ∀ {L M : List ℕ}, L.Sublist M → L.length + 1 = M.length → ∃ i : Fin M.length, L = M.eraseIdx i.val
  | _, _, .slnil, hlen => by simp at hlen
  | L, y :: ys, .cons _ hsub, hlen => by
    simp only [List.length_cons] at hlen
    have heq : L = ys := hsub.eq_of_length (by omega)
    exact ⟨⟨0, by simp⟩, by simpa using heq⟩
  | _, _, .cons_cons x hsub, hlen => by
    simp only [List.length_cons] at hlen
    rcases exists_eraseIdx_of_sublist hsub (by omega) with ⟨i, hi⟩
    refine ⟨⟨i.val + 1, by simp⟩, ?_⟩
    simp [List.eraseIdx_cons_succ, hi]

private lemma p25_prime : ∀ q ∈ P25, Nat.Prime q := by decide

private lemma p25_pairwise : P25.Pairwise (· < ·) := by decide

private lemma p22_prime (i : Fin 22) : Nat.Prime P22[i.val] := by
  fin_cases i <;> decide

private lemma p22_count (i : Fin 22) :
    ((Finset.range P22[i.val]).filter Nat.Prime).card = i.val := by
  fin_cases i <;> decide

private lemma nth_prime_p22 (i : Fin 22) : Nat.nth Nat.Prime i.val = P22[i.val] := by
  have hc : Nat.count Nat.Prime P22[i.val] = i.val := by
    rw [Nat.count_eq_card_filter_range]
    exact p22_count i
  have hnth := Nat.nth_count (p22_prime i)
  rwa [hc] at hnth

private lemma firstPrimesConcat_22 : firstPrimesConcat 22 = concatList P22 := by
  unfold firstPrimesConcat
  congr 1
  apply List.ext_getElem
  · simp [P22]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact nth_prime_p22 ⟨i, by simpa [P22] using hi2⟩

private lemma not_prefix_lt_22 : ∀ j : Fin 22,
    ¬ List.IsPrefix
      (P22.map (fun x => (Nat.digits 10 x).reverse)).flatten
      (((P25.eraseIdx j.val).map (fun x => (Nat.digits 10 x).reverse)).flatten) := by
  decide

private lemma comp_22 :
    241 < concatList (P25.eraseIdx 22) ∧ concatList (P25.eraseIdx 22) % 241 = 0 := by
  decide

private lemma comp_23 :
    7 < concatList (P25.eraseIdx 23) ∧ concatList (P25.eraseIdx 23) % 7 = 0 := by
  decide

private lemma comp_24 :
    3 < concatList (P25.eraseIdx 24) ∧ concatList (P25.eraseIdx 24) % 3 = 0 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083470.main) := by
  intro hmain
  have hpref : List.IsPrefix
      (Nat.digits 10 (firstPrimesConcat 22)).reverse
      (Nat.digits 10 (a 24)).reverse := by
    simpa using hmain 24 (by decide)
  set S : Set ℕ := {p : ℕ | Nat.Prime p ∧
    ∃ L : List ℕ, L.length = 24 ∧ L.IsChain (· < ·) ∧ (∀ q ∈ L, Nat.Prime q) ∧ concatList L = p}
  have hW_mem : W ∈ S := by
    refine ⟨prime_W, P25.eraseIdx 16, ?_, ?_, ?_, ?_⟩
    · decide
    · rw [List.isChain_iff_pairwise]; decide
    · intro q hq
      exact p25_prime q ((List.eraseIdx_sublist P25 16).mem hq)
    · decide
  have ha_mem : a 24 ∈ S := Nat.sInf_mem ⟨W, hW_mem⟩
  have ha_le : a 24 ≤ W := Nat.sInf_le hW_mem
  have ha_lt_pow : a 24 < 10 ^ 44 := lt_of_le_of_lt ha_le (by decide : W < 10 ^ 44)
  rcases ha_mem with ⟨ha_prime, L, hL_len, hL_chain, hL_pr, hL_eq⟩
  have hL_pw : L.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hL_chain
  have hL_nodup : L.Nodup := hL_pw.imp (fun h => ne_of_lt h)
  have ha_ne0 : a 24 ≠ 0 := ha_prime.ne_zero
  have hpow_dig_le : 10 ^ (Nat.digits 10 (a 24)).length ≤ 10 * a 24 :=
    Nat.base_pow_length_digits_le 10 (a 24) (by decide) ha_ne0
  have hdig_len_le : (Nat.digits 10 (a 24)).length ≤ 44 := by
    by_contra h
    have h45 : 45 ≤ (Nat.digits 10 (a 24)).length := by omega
    have hpow45 : 10 ^ 45 ≤ 10 ^ (Nat.digits 10 (a 24)).length :=
      Nat.pow_le_pow_right (by decide) h45
    have h10 : 10 * a 24 < 10 ^ 45 := by
      have : 10 ^ 45 = 10 * 10 ^ 44 := by ring
      omega
    omega
  rw [← hL_eq, digits_concatList_length] at hdig_len_le
  have hL_pos : ∀ q ∈ L, 0 < q := fun q hq => (hL_pr q hq).pos
  have hbound := list_digit_bound L hL_pos
  have hlt10 := filter_lt_10_card_le hL_nodup hL_pr
  have hfilt100_zero : (L.filter (fun q => decide (100 ≤ q))).length = 0 := by omega
  have hL_lt_100 : ∀ q ∈ L, q < 100 := by
    intro q hq
    by_contra hge
    have hmem : q ∈ L.filter (fun q => decide (100 ≤ q)) := by
      rw [List.mem_filter]
      exact ⟨hq, by simpa using Nat.le_of_not_lt hge⟩
    have hpos_len : 0 < (L.filter (fun q => decide (100 ≤ q))).length :=
      List.length_pos_of_mem hmem
    omega
  have hL_sub_P25 : ∀ q ∈ L, q ∈ P25 := fun q hq => prime_lt_100_mem (hL_pr q hq) (hL_lt_100 q hq)
  have hsub : L.Sublist P25 := sublist_of_pairwise_subset hL_pw p25_pairwise hL_sub_P25
  rcases exists_eraseIdx_of_sublist hsub (by simpa [P25] using hL_len) with ⟨i, rfl⟩
  have hprime_i : Nat.Prime (concatList (P25.eraseIdx i.val)) := by rwa [hL_eq]
  rcases i with ⟨iv, hiv⟩
  have hcases : iv < 22 ∨ iv = 22 ∨ iv = 23 ∨ iv = 24 := by
    have : iv < 25 := by simpa [P25] using hiv
    omega
  rcases hcases with h22 | rfl | rfl | rfl
  · rw [firstPrimesConcat_22, digits_concatList_reverse, ← hL_eq, digits_concatList_reverse] at hpref
    exact not_prefix_lt_22 ⟨iv, h22⟩ hpref
  · change Nat.Prime (concatList (P25.eraseIdx 22)) at hprime_i
    have hlt := comp_22.1
    rcases Nat.Prime.eq_one_or_self_of_dvd hprime_i 241 (Nat.dvd_of_mod_eq_zero comp_22.2) with h | h <;> omega
  · change Nat.Prime (concatList (P25.eraseIdx 23)) at hprime_i
    have hlt := comp_23.1
    rcases Nat.Prime.eq_one_or_self_of_dvd hprime_i 7 (Nat.dvd_of_mod_eq_zero comp_23.2) with h | h <;> omega
  · change Nat.Prime (concatList (P25.eraseIdx 24)) at hprime_i
    have hlt := comp_24.1
    rcases Nat.Prime.eq_one_or_self_of_dvd hprime_i 3 (Nat.dvd_of_mod_eq_zero comp_24.2) with h | h <;> omega
