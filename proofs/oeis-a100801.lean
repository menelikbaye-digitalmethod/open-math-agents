import OMAStatements.S_oeis_a100801

/-!
Proof of OEIS A100800 conjecture (`a n ≠ 0` for all `n ≠ 0`): every orbit of `f x = x + sumDigits x`
starting at `n > 0` returns to a multiple of `n`, via carry-routed prefixes `10^b * p` shrinking the
set of unresolved residue pairs `(r, u)` by pigeonhole.
-/

namespace A100801Local

open Nat Function

/-- The sum of the decimal digits of a natural number. -/
def sumDigits (n : ℕ) : ℕ := ((10).digits n).sum

/-- The function f(n) = n + sum of the decimal digits of n. -/
def f (n : ℕ) : ℕ := n + sumDigits n

open Classical in
/-- The first iterate of f that is a multiple of n, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  let P (k : ℕ) : Prop := n ∣ Nat.iterate f (k + 1) n
  dite (∃ k, P k)
    (fun h_exists =>
      let k₀ : ℕ := Nat.find h_exists
      Nat.iterate f (k₀ + 1) n)
    (fun _ => 0)

end A100801Local

namespace A100800Proof

open A100801Local Nat Function Finset

private lemma sum_low (d h : ℕ) (hd : d < 10) : sumDigits (d + 10 * h) = d + sumDigits h := by
  by_cases H : d ≠ 0 ∨ h ≠ 0
  · rw [sumDigits, Nat.digits_add 10 (by decide) d h hd H]; rfl
  · push Not at H; simp [H.1, H.2]

private lemma sum_block (e h r : ℕ) (hr : r < 10 ^ e) :
    sumDigits (r + 10 ^ e * h) = sumDigits r + sumDigits h := by
  induction e generalizing r with
  | zero => simp_all [sumDigits]
  | succ e ih =>
    have hr' : r / 10 < 10 ^ e := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hr)
    have hmod := Nat.mod_lt r (by decide : 0 < 10)
    rw [show r + 10 ^ (e + 1) * h = r % 10 + 10 * (r / 10 + 10 ^ e * h) by
      rw [mul_add, pow_succ', mul_assoc]; have := Nat.mod_add_div r 10; omega,
      sum_low _ _ hmod, ih _ hr', ← Nat.add_assoc, ← sum_low _ _ hmod, Nat.mod_add_div]

private lemma sum_le (k x : ℕ) (hx : x < 10 ^ k) : sumDigits x ≤ 9 * k := by
  induction k generalizing x with
  | zero => simp_all [sumDigits]
  | succ k ih =>
    have := ih (x / 10) ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hx))
    have := Nat.mod_lt x (by decide : 0 < 10)
    rw [← Nat.mod_add_div x 10, sum_low _ _ this]; omega

private lemma dvd_sum_iff {g x : ℕ} (hg : g ∣ 9) : g ∣ sumDigits x ↔ g ∣ x :=
  ((Nat.modEq_nine_digits_sum x).of_dvd hg).symm.dvd_iff (dvd_refl g)

private def nines (p : ℕ) : ℕ → ℕ
  | 0 => p
  | t + 1 => 9 + 10 * nines p t

private lemma nines_sum (p t : ℕ) : sumDigits (nines p t) = sumDigits p + 9 * t := by
  induction t with
  | zero => simp [nines]
  | succ t ih => rw [nines, sum_low _ _ (by decide), ih]; omega

private lemma nines_succ (p t : ℕ) : nines p t + 1 = 10 ^ t * (p + 1) := by
  induction t with
  | zero => simp [nines]
  | succ t ih => rw [nines, pow_succ', Nat.mul_assoc, ← ih]; omega

private inductive Flow (T h : ℕ) : ℕ → ℕ → Prop
  | stay (r : ℕ) : Flow T h r r
  | step (r : ℕ) (hr : r < T) {y : ℕ} (tail : Flow T h (r + h + sumDigits r) y) : Flow T h r y

private lemma Flow.trans {T h r z y : ℕ} (a : Flow T h r z) (b : Flow T h z y) : Flow T h r y := by
  induction a with
  | stay => exact b
  | step r hr _ ih => exact .step r hr (ih b)

private lemma Flow.shift {d h j r y : ℕ} (a : Flow (10 ^ d) (h + j) r y) (hj : j < 10) :
    Flow (10 ^ (d + 1)) h (r + 10 ^ d * j) (y + 10 ^ d * j) := by
  have hsj : sumDigits j = j := by simpa [sumDigits] using sum_low j 0 hj
  induction a with
  | stay => exact .stay _
  | step r hr _ ih =>
    refine .step _ (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (10 ^ d) (show j + 1 ≤ 10 by omega)]) ?_
    rw [sum_block _ _ _ hr, hsj]; convert ih using 1; omega

private lemma Flow.activate {b p r y : ℕ} (H : Flow (10 ^ b) (sumDigits p) r y) :
    ∃ i, f^[i] (r + 10 ^ b * p) = y + 10 ^ b * p := by
  induction H with
  | stay => exact ⟨0, rfl⟩
  | step r hr _ ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [iterate_succ_apply, f, sum_block _ _ _ hr]; convert hi using 2; ring

private def overshoot : ℕ → ℕ → ℕ → ℕ
  | 0, h, r => if r = 0 then h - 1 else r - 1
  | d + 1, h, r =>
    let B := 10 ^ (d + 1)
    if B ≤ r then r - B else if B ≤ r + h then r + h + sumDigits r - B
    else Nat.rec r (fun j z => overshoot d (h + j) z) 10

private lemma over_correct (d h r : ℕ) (hh : 0 < h) : Flow (10 ^ d) h r (overshoot d h r + 10 ^ d) := by
  induction d generalizing h r with
  | zero =>
    rw [pow_zero, overshoot]; split_ifs with hz
    · subst r; exact .step 0 (by decide) (by simp [sumDigits, Nat.sub_add_cancel (by omega : 1 ≤ h), Flow.stay])
    · rw [Nat.sub_add_cancel (by omega)]; exact .stay _
  | succ d ih =>
    rw [overshoot]; split_ifs with h1 h2
    · rw [Nat.sub_add_cancel h1]; exact .stay _
    · exact .step r (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact .stay _)
    · let z (i : ℕ) : ℕ := Nat.rec r (fun j w => overshoot d (h + j) w) i
      have H (j : ℕ) (hj : j ≤ 10) : Flow (10 ^ (d + 1)) h r (z j + 10 ^ d * j) := by
        induction j with
        | zero => simpa [z] using Flow.stay (T := 10 ^ (d + 1)) (h := h) r
        | succ j J =>
          apply (J (by omega)).trans
          convert (ih (h + j) (z j) (by omega)).shift (by omega : j < 10) using 1
          change overshoot d (h + j) (z j) + 10 ^ d * (j + 1) = (overshoot d (h + j) (z j) + 10 ^ d) + 10 ^ d * j
          ring
      simpa only [z, pow_succ] using H 10 (by decide)

private lemma flow_bounds {b H r v g : ℕ} (F : Flow (10 ^ b) (9 * H) r v) (gg : g ∣ 9)
    (rd : g ∣ r) (hstart : r < 10 ^ b + 9 * (H + b)) : g ∣ v ∧ v < 10 ^ b + 9 * (H + b) := by
  induction F with
  | stay => exact ⟨rd, hstart⟩
  | step x hx _ ih =>
    have := sum_le b x hx
    exact ih (dvd_add (dvd_add rd (dvd_mul_of_dvd_left gg _)) ((dvd_sum_iff gg).2 rd)) (by omega)

private lemma route_exit {n H b r u : ℕ} (hn : 0 < n) (hh : 0 < H) (hB : 9 * (H + b) < 10 ^ b)
    (hr : r < 10 ^ b) (rd : n.gcd 9 ∣ r) (ud : n.gcd 9 ∣ u) :
    let z := overshoot b (9 * H) r
    z < 10 ^ b ∧ n.gcd 9 ∣ z + 10 ^ b ∧ ∃ t < n, z + 10 ^ b + sumDigits z + 9 * H + 1 ≡ u + 9 * t [MOD n] := by
  dsimp only
  let z := overshoot b (9 * H) r
  have g9 := Nat.gcd_dvd_right n 9
  obtain ⟨hd, zb⟩ := flow_bounds (over_correct b (9 * H) r (by omega)) g9 rd (by omega)
  refine ⟨by omega, hd, ?_⟩
  have h10 : 10 ^ b ≡ 1 [MOD 9] := by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow b
  have ha : n.gcd 9 ∣ sumDigits z + 1 :=
    ((((Nat.modEq_nine_digits_sum z).symm.add h10.symm).of_dvd g9).dvd_iff (dvd_refl _)).2 hd
  have hc : n.gcd 9 ∣ z + 10 ^ b + sumDigits z + 9 * H + 1 := by
    rw [show z + 10 ^ b + sumDigits z + 9 * H + 1 = z + 10 ^ b + (sumDigits z + 1) + 9 * H by ring]
    exact dvd_add (dvd_add hd ha) (dvd_mul_of_dvd_left g9 _)
  obtain ⟨v, hnv, h9v⟩ := Nat.chineseRemainder' (n := n) (m := 9)
    ((Nat.modEq_zero_iff_dvd.2 hc).trans (Nat.modEq_zero_iff_dvd.2 ud).symm)
  let w := v + 9 * n * u
  have w9 : w ≡ u [MOD 9] := by simpa [w, Nat.ModEq, Nat.add_mod, Nat.mul_assoc] using h9v
  have wn : w ≡ z + 10 ^ b + sumDigits z + 9 * H + 1 [MOD n] := by
    simpa [w, Nat.ModEq, Nat.add_mod, mul_comm 9 n, Nat.mul_assoc] using hnv
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by dsimp [w]; nlinarith)).1 w9.symm
  exact ⟨j % n, Nat.mod_lt _ hn, wn.symm.trans (hj ▸ ((Nat.mod_modEq j n).symm.mul_left 9).add_left u)⟩

private def cap (n k s : ℕ) : ℕ := s + (s - n * k) * k
private def lowGap (b t : ℕ) := 10 ^ b * (10 ^ t - 1)
private def prefixUp (t q : ℕ) := nines (10 * q) t

private lemma prefix_eq (t q : ℕ) : prefixUp t q = (10 ^ t - 1) + 10 ^ (t + 1) * q := by
  have hs := nines_succ (10 * q) t
  change prefixUp t q + 1 = _ at hs
  rw [Nat.mul_add, mul_one] at hs; rw [pow_succ]
  have hp : 1 ≤ 10 ^ t := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.sub_add_cancel hp]

private lemma cover {n : ℕ} (hn : 0 < n) (k s b H : ℕ) (S : Finset (ℕ × ℕ)) (hc : S.card ≤ cap n k s)
    (hh : n * s < H) (hB : 9 * (H + b) < 10 ^ b)
    (hg : ∀ w ∈ S, w.1 < 10 ^ b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    ∃ p, 0 < p ∧ sumDigits p = 9 * H ∧ p < 10 ^ (H + s) ∧
      ∀ w ∈ S, ∃ j, f^[j] (w.1 + 10 ^ b * p) ≡ w.2 + 10 ^ b * p [MOD n] := by
  classical
  induction s generalizing b H S with
  | zero =>
    have h0 : S = ∅ := card_eq_zero.1 (by simpa [cap] using hc)
    have hp := nines_succ 0 H; simp only [zero_add, mul_one] at hp
    have : 1 < 10 ^ H := one_lt_pow₀ (by decide) (by omega)
    exact ⟨nines 0 H, by omega, by rw [nines_sum]; simp [sumDigits], by simpa using (show nines 0 H < 10 ^ H by omega), by simp [h0]⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hh
    let z (w : ℕ × ℕ) := overshoot b (9 * H) w.1
    let fits (w : ℕ × ℕ) (t : ℕ) := z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 ≡ w.2 + 9 * t [MOD n]
    have exits (w) (hw : w ∈ S) : z w < 10 ^ b ∧ n.gcd 9 ∣ z w + 10 ^ b ∧ ∃ t < n, fits w t :=
      route_exit hn (by omega) hB (hg w hw).1 (hg w hw).2.1 (hg w hw).2.2
    let pick (w : ℕ × ℕ) := if hw : w ∈ S then Nat.find (exits w hw).2.2 else 0
    have picked (w) (hw : w ∈ S) : pick w < n ∧ fits w (pick w) := by
      dsimp only [pick]; rw [dif_pos hw]; exact Nat.find_spec (exits w hw).2.2
    obtain ⟨t, ht, htc⟩ : ∃ t < n, (S.filter fun w => pick w ≠ t).card ≤ cap n k s := by
      by_cases h : S.card ≤ cap n k s
      · exact ⟨0, hn, (card_filter_le ..).trans h⟩
      have hcap : ∃ d, cap n k (s + 1) ≤ cap n k s + d + 1 ∧ d * n ≤ cap n k s := by
        by_cases hs : s < n * k
        · exact ⟨0, by simp [cap, Nat.sub_eq_zero_of_le (by omega : s + 1 ≤ n * k), Nat.sub_eq_zero_of_le hs.le], by simp⟩
        · exact ⟨k, by rw [cap, cap, show s + 1 - n * k = (s - n * k) + 1 by omega, Nat.add_mul]; omega,
            by unfold cap; rw [mul_comm k n]; omega⟩
      obtain ⟨d, hd, hprod⟩ := hcap
      by_contra! he
      have H' := card_le_mul_card_image_of_maps_to (s := S) (t := range n) (f := pick)
        (fun a ha => mem_range.2 (picked a ha).1) d fun j hj => by
          have bad := he j (mem_range.1 hj)
          have := card_filter_add_card_filter_not (s := S) (fun w => pick w = j)
          simp only [ne_eq] at bad; omega
      rw [card_range] at H'; omega
    have htH : t ≤ H := by omega
    let move (w : ℕ × ℕ) := (z w + 10 ^ b + lowGap b t, w.2 + lowGap b t)
    let U := (S.filter fun w => pick w ≠ t).image move
    have h10t : 0 < 10 ^ t := by positivity
    have h10b : 0 < 10 ^ b := by positivity
    have hUg (w) (hw : w ∈ U) : w.1 < 10 ^ (b + (t + 1)) ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2 := by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      have hvS := (mem_filter.1 hv).1; have eg := exits v hvS
      have hgap : 9 ∣ lowGap b t := by
        obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow t 10 (by decide))).1
          (by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow t : 10 ^ t ≡ 1 [MOD 9]).symm
        exact dvd_mul_of_dvd_right ⟨j, by omega⟩ _
      have gd := (Nat.gcd_dvd_right n 9).trans hgap
      refine ⟨?_, dvd_add eg.2.1 gd, dvd_add (hg v hvS).2.2 gd⟩
      have := Nat.le_mul_of_pos_right (10 ^ b) h10t
      dsimp [move, lowGap]; rw [Nat.mul_sub, mul_one, pow_add, pow_succ, ← Nat.mul_assoc]; omega
    have hroom : 9 * ((H - t) + (b + (t + 1))) < 10 ^ (b + (t + 1)) := by
      rw [pow_add, pow_succ, ← Nat.mul_assoc]; have := Nat.le_mul_of_pos_right (10 ^ b) h10t; omega
    obtain ⟨q, hq, hqw, hql, allq⟩ := ih (b + (t + 1)) (H - t) U (card_image_le.trans htc) (by omega) hroom hUg
    have hsh (e m : ℕ) : sumDigits (10 ^ e * m) = sumDigits m := by simpa [sumDigits] using sum_block e m 0 (by positivity)
    have hpw : sumDigits (prefixUp t q) = 9 * H := by
      unfold prefixUp; rw [nines_sum, show 10 * q = 10 ^ 1 * q by ring, hsh, hqw]; omega
    have hpshort : prefixUp t q < 10 ^ (H + (s + 1)) := by
      rw [show H + (s + 1) = (t + 1) + (H - t + s) by omega, pow_add, prefix_eq]
      have hx := Nat.mul_le_mul_left (10 ^ (t + 1)) (show q + 1 ≤ 10 ^ (H - t + s) by omega)
      rw [Nat.mul_add_one] at hx; rw [pow_succ] at *; omega
    refine ⟨prefixUp t q, by rw [prefix_eq]; positivity, hpw, hpshort, fun w hw => ?_⟩
    have F := over_correct b (9 * H) w.1 (by omega)
    rw [← hpw] at F; obtain ⟨j, hj⟩ := F.activate; rw [hpw] at hj
    change f^[j] (w.1 + 10 ^ b * prefixUp t q) = z w + 10 ^ b + 10 ^ b * prefixUp t q at hj
    by_cases hwin : pick w = t
    · have win := hwin ▸ (picked w hw).2
      refine ⟨j + 1, ?_⟩
      rw [iterate_succ_apply', hj]
      have hs : z w + 10 ^ b + 10 ^ b * prefixUp t q = z w + 10 ^ b * (prefixUp t q + 1) := by ring
      have H1 : z w + 10 ^ b + sumDigits (z w) + (9 * (H - t) + 1) ≡ w.2 [MOD n] := by
        apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (9 * t))
        simpa only [show 9 * t + (z w + 10 ^ b + sumDigits (z w) + (9 * (H - t) + 1)) =
          z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 by omega, Nat.add_comm (9 * t) w.2] using win
      have hpa : sumDigits (prefixUp t q + 1) = sumDigits q + 1 := by
        unfold prefixUp; rw [nines_succ, hsh, Nat.add_comm (10 * q) 1, sum_low 1 q (by decide), Nat.add_comm]
      unfold f; rw [hs, sum_block b (prefixUp t q + 1) (z w) (exits w hw).1, hpa, hqw, ← hs]
      convert H1.add_right (10 ^ b * prefixUp t q) using 1; ring
    · obtain ⟨i, hi⟩ := allq _ (mem_image_of_mem move (mem_filter.2 ⟨hw, hwin⟩))
      refine ⟨i + j, ?_⟩
      rw [iterate_add_apply, hj, show 10 ^ b * prefixUp t q = lowGap b t + 10 ^ (b + (t + 1)) * q by
        rw [prefix_eq, pow_add]; dsimp [lowGap]; ring]
      simpa only [move, Nat.add_assoc] using hi

theorem main : ∀ n : ℕ, n ≠ 0 → A100801Local.a n ≠ 0 := by
  classical
  intro n hn0
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let k := 100 * (n + 1) ^ 2; let s := n * k + n * k; let H := n * s + 1
  let b := H + s + n + 2; let E := 9 * (b + (H + s))
  have large : 20 * b < 10 ^ b := (show ∀ x, 2 ≤ x → 20 * x < 10 ^ x from fun x hx => by
    induction x, hx using Nat.le_induction with | base => decide | succ i _ ih => rw [pow_succ]; omega)
    b (by dsimp [b]; omega)
  have hc : (E + 1) * (n + 1) ≤ cap n k s := by
    change (E + 1) * (n + 1) ≤ s + (s - n * k) * k
    rw [show s - n * k = n * k by dsimp [s]; omega]
    dsimp [E, b, H, s, k]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5)]
  let S := (range (E + 1) ×ˢ range (n + 1)).filter fun w => n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2
  have Hcard : S.card ≤ cap n k s := (card_filter_le ..).trans (by simpa using hc)
  have Hgood (w) (hw : w ∈ S) : w.1 < 10 ^ b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2 := by
    obtain ⟨hb, hd⟩ := mem_filter.1 hw
    exact ⟨lt_of_lt_of_le (mem_range.1 (mem_product.1 hb).1) (by dsimp [E, b] at large ⊢; omega), hd⟩
  obtain ⟨p, hp, hpw, hpl, allp⟩ := cover hn k s b H S Hcard (by dsimp [H]; omega)
    (by dsimp [b] at large ⊢; omega) Hgood
  let A := 10 ^ b * p
  have hnA : n < A := lt_of_lt_of_le (by dsimp [b] at large ⊢; omega) (Nat.le_mul_of_pos_right _ hp)
  have hgrow (j : ℕ) : n + j ≤ f^[j] n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', f]
      have hpos : 0 < sumDigits (f^[j] n) :=
        (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 (by omega))).trans_le
          (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem _))
      omega
  have hex : ∃ j, A ≤ f^[j] n := ⟨A, by have := hgrow A; omega⟩
  have hhit := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero => simp [hi] at hhit; omega
  | succ j =>
    have hpre : f^[j] n < A := lt_of_not_ge (Nat.find_min hex (by omega))
    rw [hi] at hhit
    let r := f^[j + 1] n - A
    have hj : f^[j + 1] n = r + A := (Nat.sub_add_cancel hhit).symm
    have hr : r ≤ E := by
      have hx' : f^[j] n < 10 ^ (b + (H + s)) := by
        rw [pow_add]; exact hpre.trans (Nat.mul_lt_mul_of_pos_left hpl (by positivity))
      have := sum_le _ _ hx'
      rw [iterate_succ_apply', f] at hj; dsimp [E] at *; omega
    have g9 := Nat.gcd_dvd_right n 9; have gn := Nat.gcd_dvd_left n 9
    have gA : n.gcd 9 ∣ A := dvd_mul_of_dvd_right
      ((dvd_sum_iff g9).1 (by rw [hpw]; exact dvd_mul_of_dvd_left g9 _)) _
    have hmod9 : ∀ t, f^[t] n ≡ 2 ^ t * n [MOD 9] := fun t => by
      induction t with
      | zero => simp [Nat.ModEq]
      | succ t ih =>
        rw [iterate_succ_apply', pow_succ']
        have hf : f (f^[t] n) ≡ 2 * f^[t] n [MOD 9] := by
          simpa only [f, sumDigits, two_mul] using (Nat.modEq_nine_digits_sum _).symm.add_left _
        simpa only [mul_assoc] using hf.trans (ih.mul_left 2)
    have gr : n.gcd 9 ∣ r := (Nat.dvd_add_iff_left gA).2 <| hj ▸
      (((hmod9 (j + 1)).of_dvd g9).dvd_iff (dvd_refl _)).2 (dvd_mul_of_dvd_right gn _)
    let u := n - A % n
    have gu : n.gcd 9 ∣ u := Nat.dvd_sub gn ((Nat.dvd_mod_iff gn).2 gA)
    have hu : n ∣ u + A := ⟨A / n + 1, by
      have := Nat.mod_add_div A n; have := Nat.mod_lt A hn; dsimp [u]; rw [Nat.mul_succ]; omega⟩
    have hru : (r, u) ∈ S := mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by dsimp [u]; omega)⟩, gr, gu⟩
    obtain ⟨i, hi'⟩ := allp (r, u) hru
    have hret : ∃ t, n ∣ f^[t + 1] n := ⟨i + j, by
      rw [Nat.add_assoc, iterate_add_apply, hj]
      exact Nat.modEq_zero_iff_dvd.1 (hi'.trans (Nat.modEq_zero_iff_dvd.2 hu))⟩
    unfold a; dsimp only; rw [dif_pos hret]
    have := hgrow (Nat.find hret + 1); omega

end A100800Proof

/-- The statement's step function is the locally defined `f`. -/
private lemma digitSumStep_eq_f : OMA.S_oeis_a100801.digitSumStep = A100801Local.f := rfl

/-- A non-zero value of `a` exhibits a positive iterate divisible by `n`. -/
private lemma exists_return_of_a_ne_zero {n : ℕ} (h : A100801Local.a n ≠ 0) :
    ∃ k : ℕ, n ∣ A100801Local.f^[k + 1] n := by
  by_contra hc
  apply h
  unfold A100801Local.a
  dsimp only
  rw [dif_neg hc]

theorem OMA.solution : type_of% @OMA.S_oeis_a100801.main := by
  intro n hn
  obtain ⟨k, hk⟩ := exists_return_of_a_ne_zero (A100800Proof.main n (Nat.ne_of_gt hn))
  refine ⟨k + 1, by omega, ?_⟩
  rw [show OMA.S_oeis_a100801.digitSumStep = A100801Local.f from rfl]
  exact hk
