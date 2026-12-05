import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R3 of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.
Credit: @DPS0340

Sharpened Frei-type prime-only weight analysis and 4-way structural split on 5- and 17-divisibility
and 2-adic exponents of 5 and 17 in the case ¬ 3 ∣ n:
  * Replaces the composite-inclusive u = 5 mod 6 product up to 300 by a prime-only product
    up to 600 with telescoping tail 1 + 1/1200, separating 5 and 17 cleanly.
  * Unconditionally proves 130 ≤ a (improving .R1's 125) and source_of_repeated.
  * H1 (5 ∈ S ∧ e(5) % 4 = 2): 130 ≤ a, 13 ∣ n, e(5) % 12 = 6 → 601 ∣ n,
    e(5) % 20 = 10 → 41 ∈ S.
  * H2 (5 ∈ S ∧ 4 ∣ e(5)): weight drop from 1 + 1/25 to 1 + 1/625 boosts 218 ≤ a,
    plus 4 ≤ e(5), e(5) % 8 = 4 → 313 ∣ n, e(5) % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S.
  * H3 (¬ 5 ∣ n ∧ 17 ∈ S): proves 4 ∣ a and 4 ∣ e(17) (since 5 ∣ 17^2 + 1 kills
    e(17) % 4 = 2), boosting 236 ≤ a, plus 4 ≤ e(17) and e(17) % 8 = 4 → 41761 ∣ n.
  * H4 (¬ 5 ∣ n ∧ ¬ 17 ∣ n): proves 8 ∣ a and boosts 240 ≤ a, keeping Fermat clauses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3

namespace Erdos1052H4R3

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self
  two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos
  cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

-- Section 1. Weight identity and elementary product helpers.

theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key

theorem factor_le_pow {q e k : ℕ} (hq : 1 ≤ q) (he : k ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ k := by
  have h1 : (q : ℚ) ^ k ≤ (q : ℚ) ^ e := by
    have : q ^ k ≤ q ^ e := Nat.pow_le_pow_right hq he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ k := pow_pos (by exact_mod_cast hq) k
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem one_le_prod_rat (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prod_le_of_subset_rat {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h0 : 0 ≤ ∏ i ∈ s, f i :=
    le_trans zero_le_one (one_le_prod_rat s f fun i hi => hf i (hst hi))
  have h1 := one_le_prod_rat (t \ s) f fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

theorem tele_step {x : ℚ} (hx : 5 ≤ x) :
    (1 + 1 / x ^ 2) * (1 + 1 / (2 * (x + 6))) ≤ 1 + 1 / (2 * x) := by
  have hx0 : 0 < x := by linarith
  have e : (1 + 1 / x ^ 2) * (1 + 1 / (2 * (x + 6))) =
      1 + 1 / (2 * x) - (4 * x - 13) / (x ^ 2 * (2 * x + 12)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ (4 * x - 13) / (x ^ 2 * (2 * x + 12)) := div_nonneg (by linarith) (by positivity)
  linarith

theorem tele (T : Finset ℕ) : ∀ Y : ℕ, 5 ≤ Y → (∀ u ∈ T, u % 6 = 5 ∧ Y ≤ u) →
    ∏ u ∈ T, (1 + 1 / (u : ℚ) ^ 2) ≤ 1 + 1 / (2 * (Y : ℚ)) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro Y _ _; rw [Finset.prod_empty]
    exact le_add_of_nonneg_right (by positivity)
  | insert a s hmin ih =>
    intro Y hY hT
    have ha := hT a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hmin a h)
    rw [Finset.prod_insert has]
    have hs : ∀ u ∈ s, u % 6 = 5 ∧ a + 6 ≤ u := fun u hu => by
      have h1 := hT u (Finset.mem_insert_of_mem hu); have h2 := hmin u hu; omega
    have h1 := ih (a + 6) (by omega) hs
    have ha5 : (5 : ℚ) ≤ a := by exact_mod_cast (by omega : 5 ≤ a)
    have hYa : (Y : ℚ) ≤ a := by exact_mod_cast ha.2
    have hY0 : (5 : ℚ) ≤ Y := by exact_mod_cast hY
    have hstep := tele_step ha5
    have h2 : 1 / (2 * (a : ℚ)) ≤ 1 / (2 * (Y : ℚ)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h3 : (1 + 1 / (a : ℚ) ^ 2) * ∏ u ∈ s, (1 + 1 / (u : ℚ) ^ 2) ≤
        (1 + 1 / (a : ℚ) ^ 2) * (1 + 1 / (2 * ((a : ℚ) + 6))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ((a + 6 : ℕ) : ℚ) = (a : ℚ) + 6 := by push_cast; ring
      rw [← this]; exact h1
    linarith

theorem pairwise_step {l c : List ℕ} {m1 m2 : ℕ}
    (hl : l.Pairwise (· < ·)) (hlb : ∀ x ∈ l, 0 < x ∧ x < m1)
    (hc : c.Pairwise (· < ·)) (hclo : ∀ y ∈ c, m1 ≤ y) (hchi : ∀ y ∈ c, 0 < y ∧ y < m2)
    (hm : m1 ≤ m2) :
    (l ++ c).Pairwise (· < ·) ∧ ∀ x ∈ l ++ c, 0 < x ∧ x < m2 :=
  ⟨List.pairwise_append.mpr ⟨hl, hc, fun x hx y hy => lt_of_lt_of_le (hlb x hx).2 (hclo y hy)⟩,
   fun x hx => by
     rcases List.mem_append.mp hx with hx | hx
     · exact ⟨(hlb x hx).1, lt_of_lt_of_le (hlb x hx).2 hm⟩
     · exact hchi x hx⟩

theorem list_prod_le_of_nodup (f : ℕ → ℚ) :
    ∀ (l : List ℕ) (T : Finset ℕ), l.Nodup → (∀ x ∈ l, 1 ≤ f x) → (∀ x ∈ T, x ∈ l) →
    ∏ x ∈ T, f x ≤ (l.map f).prod
  | [], T, _, _, hsub => by
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hsub x hx
    subst hT; simp
  | a :: l, T, hnd, hf, hsub => by
    obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons]
    have hfa : 1 ≤ f a := hf a (List.mem_cons_self ..)
    have hfl : ∀ x ∈ l, 1 ≤ f x := fun x hx => hf x (List.mem_cons_of_mem a hx)
    by_cases haT : a ∈ T
    · rw [← Finset.mul_prod_erase T f haT]
      have hih := list_prod_le_of_nodup f l (T.erase a) hnd' hfl fun x hx => by
        rcases List.mem_cons.mp (hsub x (Finset.mem_of_mem_erase hx)) with rfl | hx'
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · exact hx'
      exact mul_le_mul_of_nonneg_left hih (by linarith)
    · have hih := list_prod_le_of_nodup f l T hnd' hfl fun x hx => by
        rcases List.mem_cons.mp (hsub x hx) with rfl | hx'
        · exact absurd hx haT
        · exact hx'
      have hnn : 0 ≤ (l.map f).prod := List.prod_nonneg fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; linarith [hfl x hx]
      exact hih.trans (le_mul_of_one_le_left hnn hfa)

theorem prod_append_le {l1 l2 : List ℕ} {f : ℕ → ℚ} {b1 b2 c : ℚ}
    (hb1 : 0 ≤ b1) (h2nn : 0 ≤ (l2.map f).prod)
    (h1 : (l1.map f).prod ≤ b1) (h2 : (l2.map f).prod ≤ b2) (hbc : b1 * b2 ≤ c) :
    ((l1 ++ l2).map f).prod ≤ c := by
  rw [List.map_append, List.prod_append]
  exact (mul_le_mul h1 h2 h2nn hb1).trans hbc

theorem list_map_nonneg (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).prod :=
  List.prod_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hf x hx

theorem one_le_one_add_inv_sq (x : ℕ) : (1 : ℚ) ≤ 1 + 1 / (x : ℚ) ^ 2 :=
  le_add_of_nonneg_right (by positivity)

theorem list_one_add_inv_nonneg (l : List ℕ) :
    0 ≤ (l.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod :=
  list_map_nonneg l _ fun _ _ => by positivity

theorem list_one_add_inv_sq_nonneg (l : List ℕ) :
    0 ≤ (l.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod :=
  list_map_nonneg l _ fun _ _ => by positivity

theorem one_le_list (l : List ℕ) (hl : ∀ h ∈ l, 0 < h) :
    1 ≤ (l.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons]
    have hx : (1 : ℚ) ≤ 1 + 1 / (x : ℚ) := le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le hx (ih fun h hh => hl h (List.mem_cons_of_mem x hh))

theorem take_mono (l : List ℕ) (hl : ∀ h ∈ l, 0 < h) {k m : ℕ} (hkm : k ≤ m) :
    ((l.take k).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤
      ((l.take m).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [List.take_add, List.map_append, List.prod_append]
  have h0 : (0 : ℚ) ≤ ((l.take k).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod :=
    le_trans zero_le_one (one_le_list _ fun h hh => hl h (List.mem_of_mem_take hh))
  have h1 := one_le_list ((l.drop k).take d) fun h hh =>
    hl h (List.mem_of_mem_drop (List.mem_of_mem_take hh))
  exact le_mul_of_one_le_right h0 h1

theorem list_bound (X : ℕ) (hX : 0 < X) (good : ℕ → Prop) :
    ∀ (hs : List ℕ), hs.Pairwise (· < ·) → (∀ h ∈ hs, 0 < h ∧ h < X) → ∀ lb : ℕ,
    (∀ u, good u → lb ≤ u → u < X → u ∈ hs) → ∀ T : Finset ℕ, (∀ t ∈ T, good t ∧ lb ≤ t) →
    ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤
      ((hs.take T.card).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod *
        (1 + 1 / (X : ℚ)) ^ (T.card - hs.length) := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ lb hc T hT
    simp only [List.take_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero]
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro t ht
    have htX : X ≤ t := by
      by_contra hlt
      have := hc t (hT t ht).1 (hT t ht).2 (by omega)
      simp at this
    have : (1 : ℚ) / t ≤ 1 / X :=
      one_div_le_one_div_of_le (by exact_mod_cast hX) (by exact_mod_cast htX)
    linarith
  | cons h t ih =>
    intro hpw hpos lb hc T hT
    rcases T.eq_empty_or_nonempty with hT0 | hne
    · subst hT0; simp
    · have hmT : T.min' hne ∈ T := T.min'_mem hne
      have hcard : T.card = (T.erase (T.min' hne)).card + 1 := (Finset.card_erase_add_one hmT).symm
      rw [← Finset.mul_prod_erase T (fun t : ℕ => 1 + 1 / (t : ℚ)) hmT, hcard, List.take_succ_cons,
        List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_add_right, mul_assoc]
      have hpw' := List.pairwise_cons.mp hpw
      have hh := hpos h (List.mem_cons.mpr (Or.inl rfl))
      have hhm : h ≤ T.min' hne := by
        by_cases hmX : T.min' hne < X
        · have := hc _ (hT _ hmT).1 (hT _ hmT).2 hmX
          rcases List.mem_cons.mp this with e | e
          · omega
          · exact (hpw'.1 _ e).le
        · omega
      have hih := ih hpw'.2 (fun x hx => hpos x (List.mem_cons_of_mem h hx)) (max lb (h + 1))
        (fun u hu hlb hux => by
          rcases List.mem_cons.mp (hc u hu (by omega) hux) with e | e
          · omega
          · exact e)
        (T.erase (T.min' hne)) (fun x hx => by
          have hxT := Finset.mem_of_mem_erase hx
          have hle : T.min' hne ≤ x := T.min'_le x hxT
          have hne' : x ≠ T.min' hne := Finset.ne_of_mem_erase hx
          have hlbm := (hT _ hmT).2
          exact ⟨(hT x hxT).1, by omega⟩)
      have h1 : 1 + 1 / ((T.min' hne : ℕ) : ℚ) ≤ 1 + 1 / (h : ℚ) := by
        have := one_div_le_one_div_of_le (by exact_mod_cast hh.1 : (0 : ℚ) < h)
          (by exact_mod_cast hhm : (h : ℚ) ≤ (T.min' hne : ℕ))
        linarith
      exact mul_le_mul h1 hih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

-- Section 2. Prime-only C_rest bound for q = 5 mod 6 (excluding 5 and 17), Y = 600.

theorem p5_rest_bound (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ q % 6 = 5 ∧ q ≠ 5 ∧ q ≠ 17) :
    ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ 2) ≤ (10152617 : ℚ) / 10000000 := by

  let c0 : List ℕ := [11, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101]
  let c1 : List ℕ := [107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227]
  let c2 : List ℕ := [233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347]
  let c3 : List ℕ := [353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467]
  let c4 : List ℕ := [479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599]
  let L : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4
  have hp0 : c0.Pairwise (· < ·) ∧ ∀ x ∈ c0, 0 < x ∧ x < 102 := ⟨by decide, by decide⟩
  have hp1 := pairwise_step (l := c0) (c := c1) (m1 := 102) (m2 := 228) hp0.1 hp0.2 (by decide) (by decide) (by decide) (by decide)
  have hp2 := pairwise_step (l := c0 ++ c1) (c := c2) (m1 := 228) (m2 := 348) hp1.1 hp1.2 (by decide) (by decide) (by decide) (by decide)
  have hp3 := pairwise_step (l := c0 ++ c1 ++ c2) (c := c3) (m1 := 348) (m2 := 468) hp2.1 hp2.2 (by decide) (by decide) (by decide) (by decide)
  have hp4 := pairwise_step (l := c0 ++ c1 ++ c2 ++ c3) (c := c4) (m1 := 468) (m2 := 600) hp3.1 hp3.2 (by decide) (by decide) (by decide) (by decide)
  have hnd : L.Nodup := hp4.1.imp fun h => ne_of_lt h
  have hb0 : (c0.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10136581 : ℚ) / 10000000 := by simp [c0]; norm_num
  have hb1 : (c1.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10004955 : ℚ) / 10000000 := by simp [c1]; norm_num
  have hb2 : (c2.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10001482 : ℚ) / 10000000 := by simp [c2]; norm_num
  have hb3 : (c3.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10000659 : ℚ) / 10000000 := by simp [c3]; norm_num
  have hb4 : (c4.map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10000381 : ℚ) / 10000000 := by simp [c4]; norm_num
  have hcum1 : ((c0 ++ c1).map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10141604 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_sq_nonneg _) hb0 hb1 (by norm_num)
  have hcum2 : ((c0 ++ c1 ++ c2).map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10143107 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_sq_nonneg _) hcum1 hb2 (by norm_num)
  have hcum3 : ((c0 ++ c1 ++ c2 ++ c3).map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10143776 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_sq_nonneg _) hcum2 hb3 (by norm_num)
  have hcum4 : ((c0 ++ c1 ++ c2 ++ c3 ++ c4).map (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).prod ≤ (10144163 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_sq_nonneg _) hcum3 hb4 (by norm_num)
  have hmemL : ∀ q ∈ T.filter (fun q => q < 600), q ∈ L := by
    intro q hq
    obtain ⟨hqT, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hq6, hq5, hq17⟩ := hT q hqT
    have key : ∀ s : ℕ, s.Prime → (q % s != 0 || q == s) = true := by
      intro s hs
      by_cases hd : q % s = 0
      · have := (Nat.prime_dvd_prime_iff_eq hs hqp).mp (Nat.dvd_of_mod_eq_zero hd); simp [this]
      · simp [hd]
    have hcond : (q != 5 && q != 17 && (q % 5 != 0 || q == 5) && (q % 7 != 0 || q == 7) &&
        (q % 11 != 0 || q == 11) && (q % 13 != 0 || q == 13) && (q % 17 != 0 || q == 17) &&
        (q % 19 != 0 || q == 19) && (q % 23 != 0 || q == 23)) = true := by
      simp [hq5, hq17, key 5 (by norm_num), key 7 (by norm_num), key 11 (by norm_num),
        key 13 (by norm_num), key 17 (by norm_num), key 19 (by norm_num), key 23 (by norm_num)]
    have hj : q = 6 * (q / 6) + 5 := by omega
    have hjlt : q / 6 < 100 := by omega
    rw [hj] at hcond ⊢
    revert hcond
    have hall : ∀ j : Fin 100,
        ((6 * j.1 + 5 != 5 && 6 * j.1 + 5 != 17 &&
          ((6 * j.1 + 5) % 5 != 0 || 6 * j.1 + 5 == 5) &&
          ((6 * j.1 + 5) % 7 != 0 || 6 * j.1 + 5 == 7) &&
          ((6 * j.1 + 5) % 11 != 0 || 6 * j.1 + 5 == 11) &&
          ((6 * j.1 + 5) % 13 != 0 || 6 * j.1 + 5 == 13) &&
          ((6 * j.1 + 5) % 17 != 0 || 6 * j.1 + 5 == 17) &&
          ((6 * j.1 + 5) % 19 != 0 || 6 * j.1 + 5 == 19) &&
          ((6 * j.1 + 5) % 23 != 0 || 6 * j.1 + 5 == 23)) = true) →
        6 * j.1 + 5 ∈ L := by decide
    exact hall ⟨q / 6, hjlt⟩
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q < 600)]
  have hlow : ∏ q ∈ T.filter (fun q => q < 600), (1 + 1 / (q : ℚ) ^ 2) ≤ (10144163 : ℚ) / 10000000 :=
    (list_prod_le_of_nodup (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2) L _ hnd
      (fun x _ => one_le_one_add_inv_sq x) hmemL).trans hcum4
  have hhigh : ∏ q ∈ T.filter (fun q => ¬ q < 600), (1 + 1 / (q : ℚ) ^ 2) ≤ 1 + 1 / (2 * (600 : ℚ)) :=
    tele (T.filter (fun q => ¬ q < 600)) 600 (by norm_num) fun q hq => by
      obtain ⟨hqT, hqge⟩ := Finset.mem_filter.mp hq
      exact ⟨(hT q hqT).2.1, by omega⟩
  have hnn : 0 ≤ ∏ q ∈ T.filter (fun q => ¬ q < 600), (1 + 1 / (q : ℚ) ^ 2) :=
    Finset.prod_nonneg fun _ _ => by positivity
  exact (mul_le_mul hlow hhigh hnn (by norm_num)).trans (by norm_num)

-- Section 3. Standalone chunk lemmas for the first 233 primes p = 1 mod 3 (up to 3373).

theorem p1_ch_0 :
    ([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ).length = 8 ∧
    ([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ), 1 ≤ y) ∧
    (∀ y ∈ ([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ), 0 < y ∧ y < 68) ∧
    (([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (14497843 : ℚ) / 10000000 ∧
    (∀ d : Fin 11,
      let u := 6 * (1 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([7, 13, 19, 31, 37, 43, 61, 67] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_1 :
    ([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ).length = 11 ∧
    ([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ), 68 ≤ y) ∧
    (∀ y ∈ ([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ), 0 < y ∧ y < 182) ∧
    (([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10994641 : ℚ) / 10000000 ∧
    (∀ d : Fin 19,
      let u := 6 * (12 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_2 :
    ([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ).length = 11 ∧
    ([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ), 182 ≤ y) ∧
    (∀ y ∈ ([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ), 0 < y ∧ y < 314) ∧
    (([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10461713 : ℚ) / 10000000 ∧
    (∀ d : Fin 22,
      let u := 6 * (31 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_3 :
    ([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ).length = 11 ∧
    ([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ), 314 ≤ y) ∧
    (∀ y ∈ ([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ), 0 < y ∧ y < 440) ∧
    (([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10292050 : ℚ) / 10000000 ∧
    (∀ d : Fin 21,
      let u := 6 * (53 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_4 :
    ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ).length = 11 ∧
    ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ), 440 ≤ y) ∧
    (∀ y ∈ ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ), 0 < y ∧ y < 608) ∧
    (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10209872 : ℚ) / 10000000 ∧
    (∀ d : Fin 28,
      let u := 6 * (74 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_5 :
    ([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ).length = 11 ∧
    ([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ), 608 ≤ y) ∧
    (∀ y ∈ ([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ), 0 < y ∧ y < 740) ∧
    (([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10164580 : ℚ) / 10000000 ∧
    (∀ d : Fin 22,
      let u := 6 * (102 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_6 :
    ([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ).length = 11 ∧
    ([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ), 740 ≤ y) ∧
    (∀ y ∈ ([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ), 0 < y ∧ y < 884) ∧
    (([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10135702 : ℚ) / 10000000 ∧
    (∀ d : Fin 24,
      let u := 6 * (124 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_7 :
    ([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ).length = 11 ∧
    ([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ), 884 ≤ y) ∧
    (∀ y ∈ ([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ), 0 < y ∧ y < 1052) ∧
    (([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10112134 : ℚ) / 10000000 ∧
    (∀ d : Fin 28,
      let u := 6 * (148 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_8 :
    ([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ).length = 11 ∧
    ([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ), 1052 ≤ y) ∧
    (∀ y ∈ ([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ), 0 < y ∧ y < 1214) ∧
    (([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10098043 : ℚ) / 10000000 ∧
    (∀ d : Fin 27,
      let u := 6 * (176 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_9 :
    ([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ).length = 11 ∧
    ([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ), 1214 ≤ y) ∧
    (∀ y ∈ ([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ), 0 < y ∧ y < 1400) ∧
    (([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10084985 : ℚ) / 10000000 ∧
    (∀ d : Fin 31,
      let u := 6 * (203 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_10 :
    ([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ).length = 11 ∧
    ([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ), 1400 ≤ y) ∧
    (∀ y ∈ ([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ), 0 < y ∧ y < 1550) ∧
    (([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10074651 : ℚ) / 10000000 ∧
    (∀ d : Fin 25,
      let u := 6 * (234 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_11 :
    ([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ).length = 11 ∧
    ([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ), 1550 ≤ y) ∧
    (∀ y ∈ ([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ), 0 < y ∧ y < 1700) ∧
    (([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10067546 : ℚ) / 10000000 ∧
    (∀ d : Fin 25,
      let u := 6 * (259 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_12 :
    ([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ).length = 11 ∧
    ([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ), 1700 ≤ y) ∧
    (∀ y ∈ ([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ), 0 < y ∧ y < 1862) ∧
    (([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10062049 : ℚ) / 10000000 ∧
    (∀ d : Fin 27,
      let u := 6 * (284 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_13 :
    ([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ).length = 11 ∧
    ([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ), 1862 ≤ y) ∧
    (∀ y ∈ ([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ), 0 < y ∧ y < 2030) ∧
    (([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10056372 : ℚ) / 10000000 ∧
    (∀ d : Fin 28,
      let u := 6 * (311 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_14 :
    ([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ).length = 11 ∧
    ([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ), 2030 ≤ y) ∧
    (∀ y ∈ ([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ), 0 < y ∧ y < 2222) ∧
    (([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10051609 : ℚ) / 10000000 ∧
    (∀ d : Fin 32,
      let u := 6 * (339 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_15 :
    ([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ).length = 11 ∧
    ([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ), 2222 ≤ y) ∧
    (∀ y ∈ ([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ), 0 < y ∧ y < 2378) ∧
    (([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10047822 : ℚ) / 10000000 ∧
    (∀ d : Fin 26,
      let u := 6 * (371 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_16 :
    ([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ).length = 11 ∧
    ([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ), 2378 ≤ y) ∧
    (∀ y ∈ ([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ), 0 < y ∧ y < 2594) ∧
    (([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10044260 : ℚ) / 10000000 ∧
    (∀ d : Fin 36,
      let u := 6 * (397 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_17 :
    ([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ).length = 11 ∧
    ([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ), 2594 ≤ y) ∧
    (∀ y ∈ ([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ), 0 < y ∧ y < 2732) ∧
    (([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10041082 : ℚ) / 10000000 ∧
    (∀ d : Fin 23,
      let u := 6 * (433 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_18 :
    ([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ).length = 11 ∧
    ([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ), 2732 ≤ y) ∧
    (∀ y ∈ ([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ), 0 < y ∧ y < 2954) ∧
    (([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10038862 : ℚ) / 10000000 ∧
    (∀ d : Fin 37,
      let u := 6 * (456 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_19 :
    ([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ).length = 10 ∧
    ([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ), 2954 ≤ y) ∧
    (∀ y ∈ ([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ), 0 < y ∧ y < 3122) ∧
    (([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10032828 : ℚ) / 10000000 ∧
    (∀ d : Fin 28,
      let u := 6 * (493 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_20 :
    ([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ).length = 9 ∧
    ([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ), 3122 ≤ y) ∧
    (∀ y ∈ ([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ), 0 < y ∧ y < 3272) ∧
    (([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10028039 : ℚ) / 10000000 ∧
    (∀ d : Fin 25,
      let u := 6 * (521 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_ch_21 :
    ([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ).length = 8 ∧
    ([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ).Pairwise (· < ·) ∧
    (∀ y ∈ ([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ), 3272 ≤ y) ∧
    (∀ y ∈ ([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ), 0 < y ∧ y < 3374) ∧
    (([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ).map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (10024044 : ℚ) / 10000000 ∧
    (∀ d : Fin 17,
      let u := 6 * (546 + d.1) + 1
      ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
       (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
       (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
       (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
       (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true →
      u ∈ ([3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373] : List ℕ)) :=
  ⟨by decide, by decide, by decide, by decide, by simp; norm_num, by decide⟩

theorem p1_bounds (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t % 3 = 1) :
    (T.card ≤ 8 → ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤ (14497843 : ℚ) / 10000000) ∧
    (T.card ≤ 129 → ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤ (18856529 : ℚ) / 10000000) ∧
    (T.card ≤ 216 → ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤ (19575075 : ℚ) / 10000000) ∧
    (T.card ≤ 233 → ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤ (19677161 : ℚ) / 10000000) := by

  let c0 : List ℕ := [7, 13, 19, 31, 37, 43, 61, 67]
  let c1 : List ℕ := [73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181]
  let c2 : List ℕ := [193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313]
  let c3 : List ℕ := [331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439]
  let c4 : List ℕ := [457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607]
  let c5 : List ℕ := [613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739]
  let c6 : List ℕ := [751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883]
  let c7 : List ℕ := [907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051]
  let c8 : List ℕ := [1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213]
  let c9 : List ℕ := [1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399]
  let c10 : List ℕ := [1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549]
  let c11 : List ℕ := [1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699]
  let c12 : List ℕ := [1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861]
  let c13 : List ℕ := [1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029]
  let c14 : List ℕ := [2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221]
  let c15 : List ℕ := [2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377]
  let c16 : List ℕ := [2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593]
  let c17 : List ℕ := [2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731]
  let c18 : List ℕ := [2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953]
  let c19 : List ℕ := [2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121]
  let c20 : List ℕ := [3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271]
  let c21 : List ℕ := [3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373]
  let L0 : List ℕ := c0
  let L1 : List ℕ := L0 ++ c1
  let L2 : List ℕ := L1 ++ c2
  let L3 : List ℕ := L2 ++ c3
  let L4 : List ℕ := L3 ++ c4
  let L5 : List ℕ := L4 ++ c5
  let L6 : List ℕ := L5 ++ c6
  let L7 : List ℕ := L6 ++ c7
  let L8 : List ℕ := L7 ++ c8
  let L9 : List ℕ := L8 ++ c9
  let L10 : List ℕ := L9 ++ c10
  let L11 : List ℕ := L10 ++ c11
  let L12 : List ℕ := L11 ++ c12
  let L13 : List ℕ := L12 ++ c13
  let L14 : List ℕ := L13 ++ c14
  let L15 : List ℕ := L14 ++ c15
  let L16 : List ℕ := L15 ++ c16
  let L17 : List ℕ := L16 ++ c17
  let L18 : List ℕ := L17 ++ c18
  let L19 : List ℕ := L18 ++ c19
  let L20 : List ℕ := L19 ++ c20
  let L21 : List ℕ := L20 ++ c21
  have hlen0 : L0.length = 8 := p1_ch_0.1
  have hlen1 : L1.length = 19 := by rw [List.length_append, hlen0, p1_ch_1.1]
  have hlen2 : L2.length = 30 := by rw [List.length_append, hlen1, p1_ch_2.1]
  have hlen3 : L3.length = 41 := by rw [List.length_append, hlen2, p1_ch_3.1]
  have hlen4 : L4.length = 52 := by rw [List.length_append, hlen3, p1_ch_4.1]
  have hlen5 : L5.length = 63 := by rw [List.length_append, hlen4, p1_ch_5.1]
  have hlen6 : L6.length = 74 := by rw [List.length_append, hlen5, p1_ch_6.1]
  have hlen7 : L7.length = 85 := by rw [List.length_append, hlen6, p1_ch_7.1]
  have hlen8 : L8.length = 96 := by rw [List.length_append, hlen7, p1_ch_8.1]
  have hlen9 : L9.length = 107 := by rw [List.length_append, hlen8, p1_ch_9.1]
  have hlen10 : L10.length = 118 := by rw [List.length_append, hlen9, p1_ch_10.1]
  have hlen11 : L11.length = 129 := by rw [List.length_append, hlen10, p1_ch_11.1]
  have hlen12 : L12.length = 140 := by rw [List.length_append, hlen11, p1_ch_12.1]
  have hlen13 : L13.length = 151 := by rw [List.length_append, hlen12, p1_ch_13.1]
  have hlen14 : L14.length = 162 := by rw [List.length_append, hlen13, p1_ch_14.1]
  have hlen15 : L15.length = 173 := by rw [List.length_append, hlen14, p1_ch_15.1]
  have hlen16 : L16.length = 184 := by rw [List.length_append, hlen15, p1_ch_16.1]
  have hlen17 : L17.length = 195 := by rw [List.length_append, hlen16, p1_ch_17.1]
  have hlen18 : L18.length = 206 := by rw [List.length_append, hlen17, p1_ch_18.1]
  have hlen19 : L19.length = 216 := by rw [List.length_append, hlen18, p1_ch_19.1]
  have hlen20 : L20.length = 225 := by rw [List.length_append, hlen19, p1_ch_20.1]
  have hlen21 : L21.length = 233 := by rw [List.length_append, hlen20, p1_ch_21.1]
  have hp0 : L0.Pairwise (· < ·) ∧ ∀ x ∈ L0, 0 < x ∧ x < 68 := ⟨p1_ch_0.2.1, p1_ch_0.2.2.2.1⟩
  have hp1 := pairwise_step (l := L0) (c := c1) (m1 := 68) (m2 := 182) hp0.1 hp0.2 p1_ch_1.2.1 p1_ch_1.2.2.1 p1_ch_1.2.2.2.1 (by decide)
  have hp2 := pairwise_step (l := L1) (c := c2) (m1 := 182) (m2 := 314) hp1.1 hp1.2 p1_ch_2.2.1 p1_ch_2.2.2.1 p1_ch_2.2.2.2.1 (by decide)
  have hp3 := pairwise_step (l := L2) (c := c3) (m1 := 314) (m2 := 440) hp2.1 hp2.2 p1_ch_3.2.1 p1_ch_3.2.2.1 p1_ch_3.2.2.2.1 (by decide)
  have hp4 := pairwise_step (l := L3) (c := c4) (m1 := 440) (m2 := 608) hp3.1 hp3.2 p1_ch_4.2.1 p1_ch_4.2.2.1 p1_ch_4.2.2.2.1 (by decide)
  have hp5 := pairwise_step (l := L4) (c := c5) (m1 := 608) (m2 := 740) hp4.1 hp4.2 p1_ch_5.2.1 p1_ch_5.2.2.1 p1_ch_5.2.2.2.1 (by decide)
  have hp6 := pairwise_step (l := L5) (c := c6) (m1 := 740) (m2 := 884) hp5.1 hp5.2 p1_ch_6.2.1 p1_ch_6.2.2.1 p1_ch_6.2.2.2.1 (by decide)
  have hp7 := pairwise_step (l := L6) (c := c7) (m1 := 884) (m2 := 1052) hp6.1 hp6.2 p1_ch_7.2.1 p1_ch_7.2.2.1 p1_ch_7.2.2.2.1 (by decide)
  have hp8 := pairwise_step (l := L7) (c := c8) (m1 := 1052) (m2 := 1214) hp7.1 hp7.2 p1_ch_8.2.1 p1_ch_8.2.2.1 p1_ch_8.2.2.2.1 (by decide)
  have hp9 := pairwise_step (l := L8) (c := c9) (m1 := 1214) (m2 := 1400) hp8.1 hp8.2 p1_ch_9.2.1 p1_ch_9.2.2.1 p1_ch_9.2.2.2.1 (by decide)
  have hp10 := pairwise_step (l := L9) (c := c10) (m1 := 1400) (m2 := 1550) hp9.1 hp9.2 p1_ch_10.2.1 p1_ch_10.2.2.1 p1_ch_10.2.2.2.1 (by decide)
  have hp11 := pairwise_step (l := L10) (c := c11) (m1 := 1550) (m2 := 1700) hp10.1 hp10.2 p1_ch_11.2.1 p1_ch_11.2.2.1 p1_ch_11.2.2.2.1 (by decide)
  have hp12 := pairwise_step (l := L11) (c := c12) (m1 := 1700) (m2 := 1862) hp11.1 hp11.2 p1_ch_12.2.1 p1_ch_12.2.2.1 p1_ch_12.2.2.2.1 (by decide)
  have hp13 := pairwise_step (l := L12) (c := c13) (m1 := 1862) (m2 := 2030) hp12.1 hp12.2 p1_ch_13.2.1 p1_ch_13.2.2.1 p1_ch_13.2.2.2.1 (by decide)
  have hp14 := pairwise_step (l := L13) (c := c14) (m1 := 2030) (m2 := 2222) hp13.1 hp13.2 p1_ch_14.2.1 p1_ch_14.2.2.1 p1_ch_14.2.2.2.1 (by decide)
  have hp15 := pairwise_step (l := L14) (c := c15) (m1 := 2222) (m2 := 2378) hp14.1 hp14.2 p1_ch_15.2.1 p1_ch_15.2.2.1 p1_ch_15.2.2.2.1 (by decide)
  have hp16 := pairwise_step (l := L15) (c := c16) (m1 := 2378) (m2 := 2594) hp15.1 hp15.2 p1_ch_16.2.1 p1_ch_16.2.2.1 p1_ch_16.2.2.2.1 (by decide)
  have hp17 := pairwise_step (l := L16) (c := c17) (m1 := 2594) (m2 := 2732) hp16.1 hp16.2 p1_ch_17.2.1 p1_ch_17.2.2.1 p1_ch_17.2.2.2.1 (by decide)
  have hp18 := pairwise_step (l := L17) (c := c18) (m1 := 2732) (m2 := 2954) hp17.1 hp17.2 p1_ch_18.2.1 p1_ch_18.2.2.1 p1_ch_18.2.2.2.1 (by decide)
  have hp19 := pairwise_step (l := L18) (c := c19) (m1 := 2954) (m2 := 3122) hp18.1 hp18.2 p1_ch_19.2.1 p1_ch_19.2.2.1 p1_ch_19.2.2.2.1 (by decide)
  have hp20 := pairwise_step (l := L19) (c := c20) (m1 := 3122) (m2 := 3272) hp19.1 hp19.2 p1_ch_20.2.1 p1_ch_20.2.2.1 p1_ch_20.2.2.2.1 (by decide)
  have hp21 := pairwise_step (l := L20) (c := c21) (m1 := 3272) (m2 := 3374) hp20.1 hp20.2 p1_ch_21.2.1 p1_ch_21.2.2.1 p1_ch_21.2.2.2.1 (by decide)
  have hcum0 : (L0.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (14497843 : ℚ) / 10000000 := p1_ch_0.2.2.2.2.1
  have hcum1 : (L1.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (15939858 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum0 p1_ch_1.2.2.2.2.1 (by norm_num)
  have hcum2 : (L2.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (16675822 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum1 p1_ch_2.2.2.2.2.1 (by norm_num)
  have hcum3 : (L3.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (17162840 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum2 p1_ch_3.2.2.2.2.1 (by norm_num)
  have hcum4 : (L4.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (17523040 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum3 p1_ch_4.2.2.2.2.1 (by norm_num)
  have hcum5 : (L5.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (17811435 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum4 p1_ch_5.2.2.2.2.1 (by norm_num)
  have hcum6 : (L6.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18053140 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum5 p1_ch_6.2.2.2.2.1 (by norm_num)
  have hcum7 : (L7.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18255578 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum6 p1_ch_7.2.2.2.2.1 (by norm_num)
  have hcum8 : (L8.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18434562 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum7 p1_ch_8.2.2.2.2.1 (by norm_num)
  have hcum9 : (L9.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18591229 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum8 p1_ch_9.2.2.2.2.1 (by norm_num)
  have hcum10 : (L10.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18730015 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum9 p1_ch_10.2.2.2.2.1 (by norm_num)
  have hcum11 : (L11.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18856529 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum10 p1_ch_11.2.2.2.2.1 (by norm_num)
  have hcum12 : (L12.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (18973532 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum11 p1_ch_12.2.2.2.2.1 (by norm_num)
  have hcum13 : (L13.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19080490 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum12 p1_ch_13.2.2.2.2.1 (by norm_num)
  have hcum14 : (L14.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19178963 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum13 p1_ch_14.2.2.2.2.1 (by norm_num)
  have hcum15 : (L15.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19270681 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum14 p1_ch_15.2.2.2.2.1 (by norm_num)
  have hcum16 : (L16.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19355974 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum15 p1_ch_16.2.2.2.2.1 (by norm_num)
  have hcum17 : (L17.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19435493 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum16 p1_ch_17.2.2.2.2.1 (by norm_num)
  have hcum18 : (L18.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19511024 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum17 p1_ch_18.2.2.2.2.1 (by norm_num)
  have hcum19 : (L19.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19575075 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum18 p1_ch_19.2.2.2.2.1 (by norm_num)
  have hcum20 : (L20.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19629962 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum19 p1_ch_20.2.2.2.2.1 (by norm_num)
  have hcum21 : (L21.map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (19677161 : ℚ) / 10000000 :=
    prod_append_le (by norm_num) (list_one_add_inv_nonneg _) hcum20 p1_ch_21.2.2.2.2.1 (by norm_num)
  have hcomp : ∀ u, (u.Prime ∧ u % 3 = 1) → 0 ≤ u → u < 3374 → u ∈ L21 := by
    intro u ⟨hup, hu3⟩ _ hult
    have key : ∀ s : ℕ, s.Prime → (u % s != 0 || u == s) = true := by
      intro s hs
      by_cases hd : u % s = 0
      · have := (Nat.prime_dvd_prime_iff_eq hs hup).mp (Nat.dvd_of_mod_eq_zero hd); simp [this]
      · simp [hd]
    have h2 := hup.two_le
    have hodd : u % 2 = 1 := by rcases hup.eq_two_or_odd with e | e; omega; exact e
    have hu6 : u % 6 = 1 := by omega
    have hu7 : 7 ≤ u := by omega
    have hcond : ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) &&
        (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) &&
        (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) &&
        (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) &&
        (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53)) = true := by
      simp [key 5 (by norm_num), key 7 (by norm_num), key 11 (by norm_num), key 13 (by norm_num),
        key 17 (by norm_num), key 19 (by norm_num), key 23 (by norm_num), key 29 (by norm_num),
        key 31 (by norm_num), key 37 (by norm_num), key 41 (by norm_num), key 43 (by norm_num),
        key 47 (by norm_num), key 53 (by norm_num)]
    set j := u / 6 with hjdef
    have huj : u = 6 * j + 1 := by omega
    have hjlo : 1 ≤ j := by omega
    have hjhi : j < 563 := by omega
    by_cases h0 : j < 12
    · have hm : u ∈ c0 := by have htmp := p1_ch_0.2.2.2.2.2 ⟨j - 1, by omega⟩ (by rwa [show 6 * (1 + (j - 1)) + 1 = u by omega]); rwa [show 6 * (1 + (j - 1)) + 1 = u by omega] at htmp
      exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_left c5 (List.mem_append_left c4 (List.mem_append_left c3 (List.mem_append_left c2 (List.mem_append_left c1 (hm)))))))))))))))))))))
    · 
      by_cases h1 : j < 31
      · have hm : u ∈ c1 := by have htmp := p1_ch_1.2.2.2.2.2 ⟨j - 12, by omega⟩ (by rwa [show 6 * (12 + (j - 12)) + 1 = u by omega]); rwa [show 6 * (12 + (j - 12)) + 1 = u by omega] at htmp
        exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_left c5 (List.mem_append_left c4 (List.mem_append_left c3 (List.mem_append_left c2 (List.mem_append_right L0 (hm)))))))))))))))))))))
      · 
        by_cases h2 : j < 53
        · have hm : u ∈ c2 := by have htmp := p1_ch_2.2.2.2.2.2 ⟨j - 31, by omega⟩ (by rwa [show 6 * (31 + (j - 31)) + 1 = u by omega]); rwa [show 6 * (31 + (j - 31)) + 1 = u by omega] at htmp
          exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_left c5 (List.mem_append_left c4 (List.mem_append_left c3 (List.mem_append_right L1 (hm))))))))))))))))))))
        · 
          by_cases h3 : j < 74
          · have hm : u ∈ c3 := by have htmp := p1_ch_3.2.2.2.2.2 ⟨j - 53, by omega⟩ (by rwa [show 6 * (53 + (j - 53)) + 1 = u by omega]); rwa [show 6 * (53 + (j - 53)) + 1 = u by omega] at htmp
            exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_left c5 (List.mem_append_left c4 (List.mem_append_right L2 (hm)))))))))))))))))))
          · 
            by_cases h4 : j < 102
            · have hm : u ∈ c4 := by have htmp := p1_ch_4.2.2.2.2.2 ⟨j - 74, by omega⟩ (by rwa [show 6 * (74 + (j - 74)) + 1 = u by omega]); rwa [show 6 * (74 + (j - 74)) + 1 = u by omega] at htmp
              exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_left c5 (List.mem_append_right L3 (hm))))))))))))))))))
            · 
              by_cases h5 : j < 124
              · have hm : u ∈ c5 := by have htmp := p1_ch_5.2.2.2.2.2 ⟨j - 102, by omega⟩ (by rwa [show 6 * (102 + (j - 102)) + 1 = u by omega]); rwa [show 6 * (102 + (j - 102)) + 1 = u by omega] at htmp
                exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_left c6 (List.mem_append_right L4 (hm)))))))))))))))))
              · 
                by_cases h6 : j < 148
                · have hm : u ∈ c6 := by have htmp := p1_ch_6.2.2.2.2.2 ⟨j - 124, by omega⟩ (by rwa [show 6 * (124 + (j - 124)) + 1 = u by omega]); rwa [show 6 * (124 + (j - 124)) + 1 = u by omega] at htmp
                  exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_left c7 (List.mem_append_right L5 (hm))))))))))))))))
                · 
                  by_cases h7 : j < 176
                  · have hm : u ∈ c7 := by have htmp := p1_ch_7.2.2.2.2.2 ⟨j - 148, by omega⟩ (by rwa [show 6 * (148 + (j - 148)) + 1 = u by omega]); rwa [show 6 * (148 + (j - 148)) + 1 = u by omega] at htmp
                    exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_left c8 (List.mem_append_right L6 (hm)))))))))))))))
                  · 
                    by_cases h8 : j < 203
                    · have hm : u ∈ c8 := by have htmp := p1_ch_8.2.2.2.2.2 ⟨j - 176, by omega⟩ (by rwa [show 6 * (176 + (j - 176)) + 1 = u by omega]); rwa [show 6 * (176 + (j - 176)) + 1 = u by omega] at htmp
                      exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_left c9 (List.mem_append_right L7 (hm))))))))))))))
                    · 
                      by_cases h9 : j < 234
                      · have hm : u ∈ c9 := by have htmp := p1_ch_9.2.2.2.2.2 ⟨j - 203, by omega⟩ (by rwa [show 6 * (203 + (j - 203)) + 1 = u by omega]); rwa [show 6 * (203 + (j - 203)) + 1 = u by omega] at htmp
                        exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_left c10 (List.mem_append_right L8 (hm)))))))))))))
                      · 
                        by_cases h10 : j < 259
                        · have hm : u ∈ c10 := by have htmp := p1_ch_10.2.2.2.2.2 ⟨j - 234, by omega⟩ (by rwa [show 6 * (234 + (j - 234)) + 1 = u by omega]); rwa [show 6 * (234 + (j - 234)) + 1 = u by omega] at htmp
                          exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_left c11 (List.mem_append_right L9 (hm))))))))))))
                        · 
                          by_cases h11 : j < 284
                          · have hm : u ∈ c11 := by have htmp := p1_ch_11.2.2.2.2.2 ⟨j - 259, by omega⟩ (by rwa [show 6 * (259 + (j - 259)) + 1 = u by omega]); rwa [show 6 * (259 + (j - 259)) + 1 = u by omega] at htmp
                            exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_left c12 (List.mem_append_right L10 (hm)))))))))))
                          · 
                            by_cases h12 : j < 311
                            · have hm : u ∈ c12 := by have htmp := p1_ch_12.2.2.2.2.2 ⟨j - 284, by omega⟩ (by rwa [show 6 * (284 + (j - 284)) + 1 = u by omega]); rwa [show 6 * (284 + (j - 284)) + 1 = u by omega] at htmp
                              exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_left c13 (List.mem_append_right L11 (hm))))))))))
                            · 
                              by_cases h13 : j < 339
                              · have hm : u ∈ c13 := by have htmp := p1_ch_13.2.2.2.2.2 ⟨j - 311, by omega⟩ (by rwa [show 6 * (311 + (j - 311)) + 1 = u by omega]); rwa [show 6 * (311 + (j - 311)) + 1 = u by omega] at htmp
                                exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_left c14 (List.mem_append_right L12 (hm)))))))))
                              · 
                                by_cases h14 : j < 371
                                · have hm : u ∈ c14 := by have htmp := p1_ch_14.2.2.2.2.2 ⟨j - 339, by omega⟩ (by rwa [show 6 * (339 + (j - 339)) + 1 = u by omega]); rwa [show 6 * (339 + (j - 339)) + 1 = u by omega] at htmp
                                  exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_left c15 (List.mem_append_right L13 (hm))))))))
                                · 
                                  by_cases h15 : j < 397
                                  · have hm : u ∈ c15 := by have htmp := p1_ch_15.2.2.2.2.2 ⟨j - 371, by omega⟩ (by rwa [show 6 * (371 + (j - 371)) + 1 = u by omega]); rwa [show 6 * (371 + (j - 371)) + 1 = u by omega] at htmp
                                    exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_left c16 (List.mem_append_right L14 (hm)))))))
                                  · 
                                    by_cases h16 : j < 433
                                    · have hm : u ∈ c16 := by have htmp := p1_ch_16.2.2.2.2.2 ⟨j - 397, by omega⟩ (by rwa [show 6 * (397 + (j - 397)) + 1 = u by omega]); rwa [show 6 * (397 + (j - 397)) + 1 = u by omega] at htmp
                                      exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_left c17 (List.mem_append_right L15 (hm))))))
                                    · 
                                      by_cases h17 : j < 456
                                      · have hm : u ∈ c17 := by have htmp := p1_ch_17.2.2.2.2.2 ⟨j - 433, by omega⟩ (by rwa [show 6 * (433 + (j - 433)) + 1 = u by omega]); rwa [show 6 * (433 + (j - 433)) + 1 = u by omega] at htmp
                                        exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_left c18 (List.mem_append_right L16 (hm)))))
                                      · 
                                        by_cases h18 : j < 493
                                        · have hm : u ∈ c18 := by have htmp := p1_ch_18.2.2.2.2.2 ⟨j - 456, by omega⟩ (by rwa [show 6 * (456 + (j - 456)) + 1 = u by omega]); rwa [show 6 * (456 + (j - 456)) + 1 = u by omega] at htmp
                                          exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_left c19 (List.mem_append_right L17 (hm))))
                                        · 
                                          by_cases h19 : j < 521
                                          · have hm : u ∈ c19 := by have htmp := p1_ch_19.2.2.2.2.2 ⟨j - 493, by omega⟩ (by rwa [show 6 * (493 + (j - 493)) + 1 = u by omega]); rwa [show 6 * (493 + (j - 493)) + 1 = u by omega] at htmp
                                            exact List.mem_append_left c21 (List.mem_append_left c20 (List.mem_append_right L18 (hm)))
                                          · 
                                            by_cases h20 : j < 546
                                            · have hm : u ∈ c20 := by have htmp := p1_ch_20.2.2.2.2.2 ⟨j - 521, by omega⟩ (by rwa [show 6 * (521 + (j - 521)) + 1 = u by omega]); rwa [show 6 * (521 + (j - 521)) + 1 = u by omega] at htmp
                                              exact List.mem_append_left c21 (List.mem_append_right L19 (hm))
                                            · 
                                              have hm : u ∈ c21 := by have htmp := p1_ch_21.2.2.2.2.2 ⟨j - 546, by omega⟩ (by rwa [show 6 * (546 + (j - 546)) + 1 = u by omega]); rwa [show 6 * (546 + (j - 546)) + 1 = u by omega] at htmp
                                              exact List.mem_append_right L20 (hm)
  have hlb := list_bound 3374 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1) L21
    hp21.1 hp21.2 0 hcomp T (fun t ht => ⟨hT t ht, Nat.zero_le t⟩)
  have hposL : ∀ x ∈ L21, 0 < x := fun x hx => (hp21.2 x hx).1
  have htake_sub : ∀ (a b : List ℕ) (k : ℕ), k ≤ a.length → (a ++ b).take k = a.take k :=
    fun a b k hk => List.take_append_of_le_length hk
  have htk8 : L21.take 8 = L0 := by
    rw [show L21 = L20 ++ c21 from rfl, htake_sub L20 c21 8 (by rw [hlen20]; omega)]
    rw [show L20 = L19 ++ c20 from rfl, htake_sub L19 c20 8 (by rw [hlen19]; omega)]
    rw [show L19 = L18 ++ c19 from rfl, htake_sub L18 c19 8 (by rw [hlen18]; omega)]
    rw [show L18 = L17 ++ c18 from rfl, htake_sub L17 c18 8 (by rw [hlen17]; omega)]
    rw [show L17 = L16 ++ c17 from rfl, htake_sub L16 c17 8 (by rw [hlen16]; omega)]
    rw [show L16 = L15 ++ c16 from rfl, htake_sub L15 c16 8 (by rw [hlen15]; omega)]
    rw [show L15 = L14 ++ c15 from rfl, htake_sub L14 c15 8 (by rw [hlen14]; omega)]
    rw [show L14 = L13 ++ c14 from rfl, htake_sub L13 c14 8 (by rw [hlen13]; omega)]
    rw [show L13 = L12 ++ c13 from rfl, htake_sub L12 c13 8 (by rw [hlen12]; omega)]
    rw [show L12 = L11 ++ c12 from rfl, htake_sub L11 c12 8 (by rw [hlen11]; omega)]
    rw [show L11 = L10 ++ c11 from rfl, htake_sub L10 c11 8 (by rw [hlen10]; omega)]
    rw [show L10 = L9 ++ c10 from rfl, htake_sub L9 c10 8 (by rw [hlen9]; omega)]
    rw [show L9 = L8 ++ c9 from rfl, htake_sub L8 c9 8 (by rw [hlen8]; omega)]
    rw [show L8 = L7 ++ c8 from rfl, htake_sub L7 c8 8 (by rw [hlen7]; omega)]
    rw [show L7 = L6 ++ c7 from rfl, htake_sub L6 c7 8 (by rw [hlen6]; omega)]
    rw [show L6 = L5 ++ c6 from rfl, htake_sub L5 c6 8 (by rw [hlen5]; omega)]
    rw [show L5 = L4 ++ c5 from rfl, htake_sub L4 c5 8 (by rw [hlen4]; omega)]
    rw [show L4 = L3 ++ c4 from rfl, htake_sub L3 c4 8 (by rw [hlen3]; omega)]
    rw [show L3 = L2 ++ c3 from rfl, htake_sub L2 c3 8 (by rw [hlen2]; omega)]
    rw [show L2 = L1 ++ c2 from rfl, htake_sub L1 c2 8 (by rw [hlen1]; omega)]
    rw [show L1 = L0 ++ c1 from rfl, htake_sub L0 c1 8 (by rw [hlen0])]
    rw [← hlen0, List.take_length]
  have htk129 : L21.take 129 = L11 := by
    rw [show L21 = L20 ++ c21 from rfl, htake_sub L20 c21 129 (by rw [hlen20]; omega)]
    rw [show L20 = L19 ++ c20 from rfl, htake_sub L19 c20 129 (by rw [hlen19]; omega)]
    rw [show L19 = L18 ++ c19 from rfl, htake_sub L18 c19 129 (by rw [hlen18]; omega)]
    rw [show L18 = L17 ++ c18 from rfl, htake_sub L17 c18 129 (by rw [hlen17]; omega)]
    rw [show L17 = L16 ++ c17 from rfl, htake_sub L16 c17 129 (by rw [hlen16]; omega)]
    rw [show L16 = L15 ++ c16 from rfl, htake_sub L15 c16 129 (by rw [hlen15]; omega)]
    rw [show L15 = L14 ++ c15 from rfl, htake_sub L14 c15 129 (by rw [hlen14]; omega)]
    rw [show L14 = L13 ++ c14 from rfl, htake_sub L13 c14 129 (by rw [hlen13]; omega)]
    rw [show L13 = L12 ++ c13 from rfl, htake_sub L12 c13 129 (by rw [hlen12]; omega)]
    rw [show L12 = L11 ++ c12 from rfl, htake_sub L11 c12 129 (by rw [hlen11])]
    rw [← hlen11, List.take_length]
  have htk216 : L21.take 216 = L19 := by
    rw [show L21 = L20 ++ c21 from rfl, htake_sub L20 c21 216 (by rw [hlen20]; omega)]
    rw [show L20 = L19 ++ c20 from rfl, htake_sub L19 c20 216 (by rw [hlen19])]
    rw [← hlen19, List.take_length]
  have htk233 : L21.take 233 = L21 := by rw [← hlen21, List.take_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    rw [hlen21, show T.card - 233 = 0 by omega, pow_zero, mul_one] at hlb
    exact (hlb.trans (take_mono L21 hposL hc)).trans (by rw [htk8]; exact hcum0)
  · intro hc
    rw [hlen21, show T.card - 233 = 0 by omega, pow_zero, mul_one] at hlb
    exact (hlb.trans (take_mono L21 hposL hc)).trans (by rw [htk129]; exact hcum11)
  · intro hc
    rw [hlen21, show T.card - 233 = 0 by omega, pow_zero, mul_one] at hlb
    exact (hlb.trans (take_mono L21 hposL hc)).trans (by rw [htk216]; exact hcum19)
  · intro hc
    rw [hlen21, show T.card - 233 = 0 by omega, pow_zero, mul_one] at hlb
    exact (hlb.trans (take_mono L21 hposL hc)).trans (by rw [htk233]; exact hcum21)

-- Section 4. Unified lower-bound theorem, forced prime divisors, and source_of_repeated.

theorem split_t2_bound {n : ℕ} (h3 : ¬ 3 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    {b5 b17 : ℚ} (hb5 : 1 ≤ b5) (hb17 : 1 ≤ b17)
    (h5b : 5 ∈ n.primeFactors → 1 + 1 / (5 : ℚ) ^ n.factorization 5 ≤ b5)
    (h17b : 17 ∈ n.primeFactors → 1 + 1 / (17 : ℚ) ^ n.factorization 17 ≤ b17) :
    ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q % 3 = 1),
      (1 + 1 / (q : ℚ) ^ n.factorization q) ≤ b5 * b17 * ((10152617 : ℚ) / 10000000) := by
  set T2 := (n.primeFactors.erase 2).filter (fun q => ¬ q % 3 = 1)
  have hT2mem : ∀ q ∈ T2, q.Prime ∧ q % 6 = 5 ∧ q ∈ n.primeFactors := by
    intro q hq
    obtain ⟨hqe, hq1⟩ := Finset.mem_filter.mp hq
    have hqpf := Finset.mem_of_mem_erase hqe
    have hq2ne := Finset.ne_of_mem_erase hqe
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hq3ne : q ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hqpf)
    have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with e | e; exact absurd e hq2ne; exact e
    have hqm3 : q % 3 ≠ 0 := fun h0 =>
      hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    exact ⟨hqp, by omega, hqpf⟩
  have hrest_le : ∏ q ∈ (T2.erase 5).erase 17, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      (10152617 : ℚ) / 10000000 := by
    have h1 : ∏ q ∈ (T2.erase 5).erase 17, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
        ∏ q ∈ (T2.erase 5).erase 17, (1 + 1 / (q : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
      have hqT2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
      obtain ⟨hqp, hq6, hqpf⟩ := hT2mem q hqT2
      have hev := hq2 q hqpf (by omega)
      have hpos := fact_pos hqpf
      exact factor_le_pow hqp.one_lt.le (by omega)
    refine h1.trans (p5_rest_bound _ fun q hq => ?_)
    have hne17 := Finset.ne_of_mem_erase hq
    have hq5 := Finset.mem_of_mem_erase hq
    have hne5 := Finset.ne_of_mem_erase hq5
    obtain ⟨hqp, hq6, _⟩ := hT2mem q (Finset.mem_of_mem_erase hq5)
    exact ⟨hqp, hq6, hne5, hne17⟩
  have hstep17 : ∏ q ∈ T2.erase 5, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      b17 * ((10152617 : ℚ) / 10000000) := by
    by_cases h17 : 17 ∈ T2.erase 5
    · rw [← Finset.mul_prod_erase _ _ h17]
      have h17pf := (hT2mem 17 (Finset.mem_of_mem_erase h17)).2.2
      exact mul_le_mul (h17b h17pf) hrest_le (Finset.prod_nonneg fun _ _ => by positivity) (by linarith)
    · rw [Finset.erase_eq_of_notMem h17] at hrest_le
      have hnn : (0 : ℚ) ≤ (10152617 : ℚ) / 10000000 := by norm_num
      nlinarith
  by_cases h5 : 5 ∈ T2
  · rw [← Finset.mul_prod_erase _ _ h5]
    have h5pf := (hT2mem 5 h5).2.2
    have hmul := mul_le_mul (h5b h5pf) hstep17 (Finset.prod_nonneg fun _ _ => by positivity) (by linarith)
    linarith [show b5 * (b17 * ((10152617 : ℚ) / 10000000)) = b5 * b17 * ((10152617 : ℚ) / 10000000) by ring]
  · rw [Finset.erase_eq_of_notMem h5] at hstep17
    have hnn : (0 : ℚ) ≤ b17 * ((10152617 : ℚ) / 10000000) := by
      have : (0 : ℚ) ≤ (10152617 : ℚ) / 10000000 := by norm_num
      nlinarith
    nlinarith

theorem lower_bound_param {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (he : padicValNat 2 n % 2 = 0)
    (h2le : 2 ≤ padicValNat 2 n) (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hz : ∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1)
    {b5 b17 : ℚ} (hb5 : 1 ≤ b5) (hb17 : 1 ≤ b17)
    (h5b : 5 ∈ n.primeFactors → 1 + 1 / (5 : ℚ) ^ n.factorization 5 ≤ b5)
    (h17b : 17 ∈ n.primeFactors → 1 + 1 / (17 : ℚ) ^ n.factorization 17 ≤ b17)
    (kmax : ℕ) (Bk : ℚ)
    (hBk : ((n.primeFactors.erase 2).filter (fun q => q % 3 = 1)).card ≤ kmax →
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ)) ≤ Bk)
    (hsmall : (14497843 : ℚ) / 10000000 * (b5 * b17 * ((10152617 : ℚ) / 10000000)) < 8 / 5)
    (hbig : Bk * (b5 * b17 * ((10152617 : ℚ) / 10000000)) < 2048 / 1025) :
    kmax + 1 ≤ padicValNat 2 n := by
  have hn : n ≠ 0 := h.2.ne'
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  set T := n.primeFactors.erase 2
  have hT1_le : ∏ q ∈ T.filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      ∏ q ∈ T.filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ)) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
    have hqpf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
    have h1 := factor_le_pow (k := 1) (Nat.prime_of_mem_primeFactors hqpf).one_lt.le (fact_pos hqpf)
    simpa using h1
  have hT2_le := split_t2_bound h3 hq2 hb5 hb17 h5b h17b
  have hcardT : T.card ≤ padicValNat 2 n + 1 := by
    have := card_odd_primeFactors_le h; rwa [Finset.filter_ne'] at this
  obtain ⟨z, hzS, hz3, -⟩ := hz
  have hzT2 : z ∈ T.filter (fun q => ¬ q % 3 = 1) := by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2, ?_⟩, by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩
  have hc12 := Finset.card_filter_add_card_filter_not (s := T) (fun q => q % 3 = 1)
  have hc2pos : 0 < (T.filter (fun q => ¬ q % 3 = 1)).card := Finset.card_pos.mpr ⟨z, hzT2⟩
  have hk : (T.filter (fun q => q % 3 = 1)).card ≤ padicValNat 2 n := by omega
  have hT1_p : ∀ q ∈ T.filter (fun q => q % 3 = 1), q.Prime ∧ q % 3 = 1 := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1),
     (Finset.mem_filter.mp hq).2⟩
  by_contra hlt
  have ha_le : padicValNat 2 n ≤ kmax := by omega
  have hsplit : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) =
      (∏ q ∈ T.filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ) ^ n.factorization q)) *
        ∏ q ∈ T.filter (fun q => ¬ q % 3 = 1), (1 + 1 / (q : ℚ) ^ n.factorization q) :=
    (Finset.prod_filter_mul_prod_filter_not T (fun q => q % 3 = 1) _).symm
  have hT0 : 0 ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hT2nn : 0 ≤ ∏ q ∈ T.filter (fun q => ¬ q % 3 = 1), (1 + 1 / (q : ℚ) ^ n.factorization q) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hT1nn : 0 ≤ ∏ q ∈ T.filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  rcases Nat.lt_or_ge (padicValNat 2 n) 10 with hsm | hge10
  · have h8 := (p1_bounds (T.filter (fun q => q % 3 = 1)) hT1_p).1 (by omega)
    have h2a : (4 : ℚ) ≤ 2 ^ padicValNat 2 n := by
      have : 2 ^ 2 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) h2le
      exact_mod_cast this
    have hw : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 5 / 4 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) h2a; linarith
    have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) < 8 / 5 := by
      rw [hsplit]
      exact (mul_le_mul (hT1_le.trans h8) hT2_le hT2nn (by norm_num)).trans_lt hsmall
    nlinarith
  · have hB := hBk (by omega)
    have h2a : (1024 : ℚ) ≤ 2 ^ padicValNat 2 n := by
      have : 2 ^ 10 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) hge10
      exact_mod_cast this
    have hw : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1025 / 1024 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1024) h2a; linarith
    have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) < 2048 / 1025 := by
      rw [hsplit]
      have hBnn : 0 ≤ Bk := le_trans hT1nn hB
      exact (mul_le_mul (hT1_le.trans hB) hT2_le hT2nn hBnn).trans_lt hbig
    nlinarith

theorem factor_dvd_n {n p d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : q ∣ 1 + p ^ d) : q ∣ n := by
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  exact dvd_of_dvd_two_mul (cop2 hq hq2)
    (dvd_two_mul_of_src h hpf (hdvd.trans (one_add_pow_dvd_of_odd_mul hmod)))

theorem mem_S_of_mod3_two {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hqp : q.Prime) (hqne2 : q ≠ 2) (hq3 : q % 3 = 2) (hqn : q ∣ n) : q ∈ S := by
  have hpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev := hq2 q hpf hq3
  exact (hS q).mpr ⟨hqp, hqne2, (hqp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z ≠ 2)
    (hzz : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  by_cases hex : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q
  · exact Or.inr hex
  · left
    have hR : ¬ z ∣ ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) := by
      intro hd
      obtain ⟨q, hq, hzq⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
      have hq1 := Finset.mem_of_mem_erase hq
      by_cases hqz : q = z
      · subst hqz
        have he := fact_pos hq1
        have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        have : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact hzq)
        exact hz.one_lt.ne' (Nat.dvd_one.mp this)
      · exact hex ⟨q, hq1, Finset.ne_of_mem_erase hq, hqz, hzq⟩
    have hcop : Nat.Coprime (z ^ 2) (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hz).mpr hR)
    have hd : z ^ 2 ∣ (1 + 2 ^ n.factorization 2) *
        ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) := by
      rw [E]; exact Dvd.dvd.mul_left hzz 2
    have := hcop.dvd_of_dvd_mul_right hd
    rwa [add_comm, fact2_eq n] at this

theorem round_up_4 {a : ℕ} (ha : 4 ∣ a) (h234 : 234 ≤ a) : 236 ≤ a := by omega
theorem round_up_8 {a : ℕ} (ha : 8 ∣ a) (h234 : 234 ≤ a) : 240 ≤ a := by omega
theorem round_up_even {a k : ℕ} (ha : a % 2 = 0) (hk : k ≤ a) (hkodd : k % 2 = 1) : k + 1 ≤ a := by omega
theorem div_four_of_even_ne_two {e : ℕ} (hev : e % 2 = 0) (hpos : 1 ≤ e) (hne : e % 4 ≠ 2) :
    e % 4 = 0 ∧ 4 ≤ e := by omega
theorem four_dvd_of_even_ne_two {a : ℕ} (hev : a % 2 = 0) (hne : a % 4 ≠ 2) : 4 ∣ a := by omega
theorem eight_dvd_of_four_ne_four {a : ℕ} (h4 : 4 ∣ a) (hne : a % 8 ≠ 4) : 8 ∣ a := by omega

end Erdos1052H4R3

-- H1: ¬ 3 | n, 5 in S, e(5) = 2 mod 4, a >= 130, 13 | n, plus forced divisors for e(5) mod 12, 20.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    5 ∈ S → n.factorization 5 % 4 = 2 → 13 ∣ n →
    (n.factorization 5 % 12 = 6 → 601 ∣ n) →
    (n.factorization 5 % 20 = 10 → 41 ∈ S) →
    padicValNat 2 n ≤ A

-- H2: ¬ 3 | n, 5 in S, 4 | e(5), a >= 218, plus forced divisors for e(5) mod 8, 16.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 218 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    5 ∈ S → 4 ≤ n.factorization 5 → n.factorization 5 % 4 = 0 →
    (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (n.factorization 5 % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S) →
    padicValNat 2 n ≤ A

-- H3: ¬ 3 | n, ¬ 5 | n, 17 in S, 4 | a, 4 | e(17), a >= 236, e(17) % 8 = 4 -> 41761 | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 4 ∣ padicValNat 2 n → 236 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → 17 ∈ S → 4 ≤ n.factorization 17 → n.factorization 17 % 4 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) →
    padicValNat 2 n ≤ A

-- H4: ¬ 3 | n, ¬ 5 | n, ¬ 17 | n, 8 | a, a >= 240, keeping Fermat clauses for 257 and 65537.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 8 ∣ padicValNat 2 n → 240 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → ¬ 17 ∣ n →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc hna h3n he h2le hsimp hq2 hz h5f h17f h257f h65537f hcard => ?_⟩
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzz⟩ := (hS z).mp hzm
    exact Erdos1052H4R3.source_of_repeated h hzp hz2 hzz
  have hT1_p : ∀ q ∈ (n.primeFactors.erase 2).filter (fun q => q % 3 = 1), q.Prime ∧ q % 3 = 1 :=
    fun q hq => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1),
      (Finset.mem_filter.mp hq).2⟩
  have hbnd := Erdos1052H4R3.p1_bounds _ hT1_p
  by_cases h5S : 5 ∈ S
  · have h5n : 5 ∣ n := dvd_trans (dvd_pow_self 5 (by decide)) ((hS 5).mp h5S).2.2
    have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, h.2.ne'⟩
    have h5ev : n.factorization 5 % 2 = 0 := hq2 5 h5pf (by decide)
    have h5pos : 1 ≤ n.factorization 5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h5pf
    by_cases h5m4 : n.factorization 5 % 4 = 2
    · have h130 : 130 ≤ padicValNat 2 n :=
        Erdos1052H4R3.lower_bound_param h hS h3n he h2le hq2 hz (b5 := 26 / 25) (b17 := 290 / 289)
          (by norm_num) (by norm_num)
          (fun _ => by
            have h2 : 2 ≤ n.factorization 5 :=
              ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mp ((hS 5).mp h5S).2.2
            have := Erdos1052H4R3.factor_le_pow (q := 5) (k := 2) (by decide) h2
            norm_num at this ⊢; exact this)
          (fun hpf => by
            have h17S := Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
              (Nat.dvd_of_mem_primeFactors hpf)
            have h2 : 2 ≤ n.factorization 17 :=
              ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((hS 17).mp h17S).2.2
            have := Erdos1052H4R3.factor_le_pow (q := 17) (k := 2) (by decide) h2
            norm_num at this ⊢; exact this)
          129 ((18856529 : ℚ) / 10000000) hbnd.2.1 (by norm_num) (by norm_num)
      have h13 : 13 ∣ n := Erdos1052H4R3.factor_dvd_n (d := 2) h (by norm_num) h5n
        (by norm_num) (by decide) h5m4 (by norm_num)
      have h601 : n.factorization 5 % 12 = 6 → 601 ∣ n := fun hm =>
        Erdos1052H4R3.factor_dvd_n (d := 6) h (by norm_num) h5n
          (by norm_num) (by decide) hm (by norm_num)
      have h41 : n.factorization 5 % 20 = 10 → 41 ∈ S := fun hm =>
        Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
          (Erdos1052H4R3.factor_dvd_n (d := 10) h (by norm_num) h5n
            (by norm_num) (by decide) hm (by norm_num))
      exact (h1 n h S hS hc hna h3n he h130 hsimp hq2 hz hcard hsrc h5S h5m4 h13 h601 h41).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · obtain ⟨h5m0, h5ge4⟩ := Erdos1052H4R3.div_four_of_even_ne_two h5ev h5pos h5m4
      have h217 : 217 ≤ padicValNat 2 n :=
        Erdos1052H4R3.lower_bound_param h hS h3n he h2le hq2 hz (b5 := 626 / 625) (b17 := 290 / 289)
          (by norm_num) (by norm_num)
          (fun _ => by
            have := Erdos1052H4R3.factor_le_pow (q := 5) (k := 4) (by decide) h5ge4
            norm_num at this ⊢; exact this)
          (fun hpf => by
            have h17S := Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
              (Nat.dvd_of_mem_primeFactors hpf)
            have h2 : 2 ≤ n.factorization 17 :=
              ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((hS 17).mp h17S).2.2
            have := Erdos1052H4R3.factor_le_pow (q := 17) (k := 2) (by decide) h2
            norm_num at this ⊢; exact this)
          216 ((19575075 : ℚ) / 10000000) hbnd.2.2.1 (by norm_num) (by norm_num)
      have h218 : 218 ≤ padicValNat 2 n := Erdos1052H4R3.round_up_even he h217 (by decide)
      have h313 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H4R3.factor_dvd_n (d := 4) h (by norm_num) h5n
          (by norm_num) (by decide) hm (by norm_num)
      have h17_11489 : n.factorization 5 % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S := fun hm =>
        ⟨Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
          (Erdos1052H4R3.factor_dvd_n (d := 8) h (by norm_num) h5n
            (by norm_num) (by decide) hm (by norm_num)),
         Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
          (Erdos1052H4R3.factor_dvd_n (d := 8) h (by norm_num) h5n
            (by norm_num) (by decide) hm (by norm_num))⟩
      exact (h2 n h S hS hc hna h3n he h218 hsimp hq2 hz hcard hsrc h5S h5ge4 h5m0 h313 h17_11489).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · have hn5 : ¬ 5 ∣ n := fun hd =>
      h5S (Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide) hd)
    have h4a : 4 ∣ padicValNat 2 n :=
      Erdos1052H4R3.four_dvd_of_even_ne_two he (fun h2 => h5S (h5f h2))
    by_cases h17S : 17 ∈ S
    · have h17n : 17 ∣ n := dvd_trans (dvd_pow_self 17 (by decide)) ((hS 17).mp h17S).2.2
      have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, h.2.ne'⟩
      have h17ev : n.factorization 17 % 2 = 0 := hq2 17 h17pf (by decide)
      have h17pos : 1 ≤ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h17pf
      have h17ne2 : n.factorization 17 % 4 ≠ 2 := fun hm =>
        hn5 (Erdos1052H4R3.factor_dvd_n (d := 2) h (by norm_num) h17n
          (by norm_num) (by decide) hm (by norm_num))
      obtain ⟨h17m0, h17ge4⟩ := Erdos1052H4R3.div_four_of_even_ne_two h17ev h17pos h17ne2
      have h234 : 234 ≤ padicValNat 2 n :=
        Erdos1052H4R3.lower_bound_param h hS h3n he h2le hq2 hz (b5 := 1) (b17 := 83522 / 83521)
          (by norm_num) (by norm_num)
          (fun hpf => absurd (Nat.dvd_of_mem_primeFactors hpf) hn5)
          (fun _ => by
            have := Erdos1052H4R3.factor_le_pow (q := 17) (k := 4) (by decide) h17ge4
            norm_num at this ⊢; exact this)
          233 ((19677161 : ℚ) / 10000000) hbnd.2.2.2 (by norm_num) (by norm_num)
      have h236 : 236 ≤ padicValNat 2 n := Erdos1052H4R3.round_up_4 h4a h234
      have h41761 : n.factorization 17 % 8 = 4 → 41761 ∣ n := fun hm =>
        Erdos1052H4R3.factor_dvd_n (d := 4) h (by norm_num) h17n
          (by norm_num) (by decide) hm (by norm_num)
      exact (h3 n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S h17ge4 h17m0 h41761).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hn17 : ¬ 17 ∣ n := fun hd =>
        h17S (Erdos1052H4R3.mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide) hd)
      have h8a : 8 ∣ padicValNat 2 n :=
        Erdos1052H4R3.eight_dvd_of_four_ne_four h4a (fun h4 => h17S (h17f h4))
      have h234 : 234 ≤ padicValNat 2 n :=
        Erdos1052H4R3.lower_bound_param h hS h3n he h2le hq2 hz (b5 := 1) (b17 := 1)
          (by norm_num) (by norm_num)
          (fun hpf => absurd (Nat.dvd_of_mem_primeFactors hpf) hn5)
          (fun hpf => absurd (Nat.dvd_of_mem_primeFactors hpf) hn17)
          233 ((19677161 : ℚ) / 10000000) hbnd.2.2.2 (by norm_num) (by norm_num)
      have h240 : 240 ≤ padicValNat 2 n := Erdos1052H4R3.round_up_8 h8a h234
      exact (h4 n h S hS hc hna h3n h8a h240 hsimp hq2 hz hcard hsrc hn5 hn17 h257f h65537f).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3
