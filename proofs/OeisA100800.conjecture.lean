import FormalConjectures.OEIS.«100800»

open OeisA100800 Nat Function Finset

private def ni (p : ℕ) : ℕ → ℕ | 0 => p | t + 1 => 9 + 10 * ni p t

private inductive Fl (T h : ℕ) : ℕ → ℕ → Prop
  | s (r) : Fl T h r r
  | p (r) (_ : r < T) {y} (_ : Fl T h (r + h + sumDigits r) y) : Fl T h r y

private def ov : ℕ → ℕ → ℕ → ℕ
  | 0, h, r => if r = 0 then h - 1 else r - 1
  | d + 1, h, r =>
    let B := 10 ^ (d + 1)
    if B ≤ r then r - B else if B ≤ r + h then r + h + sumDigits r - B
    else Nat.rec r (fun j z => ov d (h + j) z) 10

private lemma sl (d h : ℕ) (hd : d < 10) : sumDigits (d + 10 * h) = d + sumDigits h := by
  by_cases H : d ≠ 0 ∨ h ≠ 0
  · rw [sumDigits, Nat.digits_add 10 (by decide) d h hd H]; rfl
  · grind

private lemma sb (e h r : ℕ) (hr : r < 10 ^ e) : sumDigits (r + 10 ^ e * h) = sumDigits r + sumDigits h := by
  induction e generalizing r with
  | zero => simp_all [sumDigits]
  | succ e ih =>
    have hr' : r / 10 < 10 ^ e := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hr)
    have hm := Nat.mod_lt r (by decide : 0 < 10)
    rw [show r + 10 ^ (e + 1) * h = r % 10 + 10 * (r / 10 + 10 ^ e * h) by
      rw [mul_add, pow_succ', mul_assoc]; have := Nat.mod_add_div r 10; omega,
      sl _ _ hm, ih _ hr', ← Nat.add_assoc, ← sl _ _ hm, Nat.mod_add_div]

private lemma sle (k x : ℕ) (hx : x < 10 ^ k) : sumDigits x ≤ 9 * k := by
  induction k generalizing x with
  | zero => simp_all [sumDigits]
  | succ k ih =>
    have := ih (x / 10) ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hx))
    have := Nat.mod_lt x (by decide : 0 < 10)
    rw [← Nat.mod_add_div x 10, sl _ _ this]; omega

private lemma ns (p t : ℕ) : sumDigits (ni p t) = sumDigits p + 9 * t := by
  induction t with | zero => simp [ni] | succ _ ih => rw [ni, sl _ _ (by decide), ih]; omega

private lemma nc (p t : ℕ) : ni p t + 1 = 10 ^ t * (p + 1) := by
  induction t with | zero => simp [ni] | succ _ ih => rw [ni, pow_succ', Nat.mul_assoc, ← ih]; omega

private lemma ft {T h r z y : ℕ} (a : Fl T h r z) (b : Fl T h z y) : Fl T h r y := by
  induction a with | s => exact b | p r hr _ ih => exact .p r hr (ih b)

private lemma fs {d h j r y : ℕ} (a : Fl (10 ^ d) (h + j) r y) (hj : j < 10) :
    Fl (10 ^ (d + 1)) h (r + 10 ^ d * j) (y + 10 ^ d * j) := by
  have hsj : sumDigits j = j := by simpa [sumDigits] using sl j 0 hj
  induction a with
  | s => exact .s _
  | p r hr _ ih =>
    refine .p _ (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (10 ^ d) (show j + 1 ≤ 10 by omega)]) ?_
    rw [sb _ _ _ hr, hsj]; convert ih using 1; omega

private lemma fa {b p r y : ℕ} (H : Fl (10 ^ b) (sumDigits p) r y) :
    ∃ i, f^[i] (r + 10 ^ b * p) = y + 10 ^ b * p := by
  induction H with
  | s => exact ⟨0, rfl⟩
  | p r hr _ ih =>
    have ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rw [iterate_succ_apply, f, sb _ _ _ hr]; convert hi using 2; ring⟩

private lemma oc (d h r : ℕ) (hh : 0 < h) : Fl (10 ^ d) h r (ov d h r + 10 ^ d) := by
  induction d generalizing h r with
  | zero =>
    rw [pow_zero, ov]; split_ifs with hz
    · subst r; exact .p 0 (by decide) (by simp [sumDigits, Nat.sub_add_cancel (by omega : 1 ≤ h), Fl.s])
    · rw [Nat.sub_add_cancel (by omega)]; exact .s _
  | succ d ih =>
    rw [ov]; split_ifs with h1 h2
    · rw [Nat.sub_add_cancel h1]; exact .s _
    · exact .p r (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact .s _)
    · let z (i : ℕ) : ℕ := Nat.rec r (fun j w => ov d (h + j) w) i
      have H (j : ℕ) (hj : j ≤ 10) : Fl (10 ^ (d + 1)) h r (z j + 10 ^ d * j) := by
        induction j with
        | zero => simpa [z] using Fl.s (T := 10 ^ (d + 1)) (h := h) r
        | succ j J =>
          apply ft (J (by omega))
          convert fs (ih (h + j) (z j) (by omega)) (by omega : j < 10) using 1
          change ov d (h + j) (z j) + 10 ^ d * (j + 1) = (ov d (h + j) (z j) + 10 ^ d) + 10 ^ d * j; ring
      simpa only [z, pow_succ] using H 10 (by decide)

private lemma fb {b H r v g : ℕ} (F : Fl (10 ^ b) (9 * H) r v) (gg : g ∣ 9) (rd : g ∣ r)
    (hs : r < 10 ^ b + 9 * (H + b)) : g ∣ v ∧ v < 10 ^ b + 9 * (H + b) := by
  induction F with
  | s => exact ⟨rd, hs⟩
  | p x hx _ ih =>
    have := sle b x hx
    exact ih (dvd_add (dvd_add rd (dvd_mul_of_dvd_left gg _)) ((((Nat.modEq_nine_digits_sum x).of_dvd gg).symm.dvd_iff (dvd_refl g)).2 rd)) (by omega)

private def cp (n k s : ℕ) : ℕ := s + (s - n * k) * k

private lemma cov {n : ℕ} (hn : 0 < n) (k s b H : ℕ) (S : Finset (ℕ × ℕ)) (hc : S.card ≤ cp n k s)
    (hh : n * s < H) (hB : 9 * (H + b) < 10 ^ b) (hg : ∀ w ∈ S, w.1 < 10 ^ b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    ∃ p, 0 < p ∧ sumDigits p = 9 * H ∧ p < 10 ^ (H + s) ∧
      ∀ w ∈ S, ∃ j, f^[j] (w.1 + 10 ^ b * p) ≡ w.2 + 10 ^ b * p [MOD n] := by
  classical
  induction s generalizing b H S with
  | zero =>
    have h0 : S = ∅ := card_eq_zero.1 (by simpa [cp] using hc)
    have hp := nc 0 H; simp only [zero_add, mul_one] at hp
    have : 1 < 10 ^ H := one_lt_pow₀ (by decide) (by omega)
    exact ⟨ni 0 H, by omega, by rw [ns]; simp [sumDigits], by simpa using (show ni 0 H < 10 ^ H by omega), by simp [h0]⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hh
    let z (w : ℕ × ℕ) := ov b (9 * H) w.1
    let fits (w : ℕ × ℕ) (t : ℕ) := z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 ≡ w.2 + 9 * t [MOD n]
    have ex (w) (hw : w ∈ S) : z w < 10 ^ b ∧ n.gcd 9 ∣ z w + 10 ^ b ∧ ∃ t < n, fits w t := by
      have g9 := Nat.gcd_dvd_right n 9
      have ⟨hd, zb⟩ := fb (oc b (9 * H) w.1 (by omega)) g9 (hg w hw).2.1 (by have := (hg w hw).1; omega)
      refine ⟨by dsimp [z]; omega, hd, ?_⟩
      have h10 : 10 ^ b ≡ 1 [MOD 9] := by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow b
      have ha : n.gcd 9 ∣ sumDigits (z w) + 1 :=
        ((((Nat.modEq_nine_digits_sum (z w)).symm.add h10.symm).of_dvd g9).dvd_iff (dvd_refl _)).2 hd
      have hcd : n.gcd 9 ∣ z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 := by
        rw [show z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 = z w + 10 ^ b + (sumDigits (z w) + 1) + 9 * H by ring]
        exact dvd_add (dvd_add hd ha) (dvd_mul_of_dvd_left g9 _)
      have ⟨v, hnv, h9v⟩ := Nat.chineseRemainder' (n := n) (m := 9)
        ((Nat.modEq_zero_iff_dvd.2 hcd).trans (Nat.modEq_zero_iff_dvd.2 (hg w hw).2.2).symm)
      let W := v + 9 * n * w.2
      have w9 : W ≡ w.2 [MOD 9] := by simpa [W, Nat.ModEq, Nat.add_mod, Nat.mul_assoc] using h9v
      have wn : W ≡ z w + 10 ^ b + sumDigits (z w) + 9 * H + 1 [MOD n] := by
        simpa [W, Nat.ModEq, Nat.add_mod, mul_comm 9 n, Nat.mul_assoc] using hnv
      have ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by dsimp [W]; nlinarith)).1 w9.symm
      exact ⟨j % n, Nat.mod_lt _ hn, wn.symm.trans (hj ▸ ((Nat.mod_modEq j n).symm.mul_left 9).add_left w.2)⟩
    let pk (w : ℕ × ℕ) := if hw : w ∈ S then Nat.find (ex w hw).2.2 else 0
    have pkd (w) (hw : w ∈ S) : pk w < n ∧ fits w (pk w) := by grind
    have ⟨t, ht, htc⟩ : ∃ t < n, (S.filter fun w => pk w ≠ t).card ≤ cp n k s := by
      by_cases h : S.card ≤ cp n k s
      · exact ⟨0, hn, (card_filter_le ..).trans h⟩
      have ⟨d, hd, hp⟩ : ∃ d, cp n k (s + 1) ≤ cp n k s + d + 1 ∧ d * n ≤ cp n k s := by
        by_cases hs : s < n * k
        · exact ⟨0, by simp [cp, Nat.sub_eq_zero_of_le (by omega : s + 1 ≤ n * k), Nat.sub_eq_zero_of_le hs.le], by simp⟩
        · exact ⟨k, by rw [cp, cp, show s + 1 - n * k = (s - n * k) + 1 by omega, Nat.add_mul]; omega,
            by unfold cp; rw [mul_comm k n]; omega⟩
      by_contra! he
      have H' := card_le_mul_card_image_of_maps_to (s := S) (t := range n) (f := pk)
        (fun a ha => mem_range.2 (pkd a ha).1) d fun j hj => by
          have := card_filter_add_card_filter_not (s := S) (fun w => pk w = j); grind
      grind
    let gap := 10 ^ b * (10 ^ t - 1)
    let mv (w : ℕ × ℕ) := (z w + 10 ^ b + gap, w.2 + gap)
    let U := (S.filter fun w => pk w ≠ t).image mv
    have h10t : 0 < 10 ^ t := by positivity
    have hUg (w) (hw : w ∈ U) : w.1 < 10 ^ (b + (t + 1)) ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2 := by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      have hvS := (mem_filter.1 hv).1; have eg := ex v hvS
      have hgap : 9 ∣ gap := by
        have ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow t 10 (by decide))).1
          (by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow t : 10 ^ t ≡ 1 [MOD 9]).symm
        exact dvd_mul_of_dvd_right ⟨j, by omega⟩ _
      have gd := (Nat.gcd_dvd_right n 9).trans hgap
      refine ⟨?_, dvd_add eg.2.1 gd, dvd_add (hg v hvS).2.2 gd⟩
      have := Nat.le_mul_of_pos_right (10 ^ b) h10t
      dsimp [mv, gap]; rw [Nat.mul_sub, pow_add, pow_succ, ← Nat.mul_assoc]; omega
    have hrm : 9 * ((H - t) + (b + (t + 1))) < 10 ^ (b + (t + 1)) := by
      rw [pow_add, pow_succ, ← Nat.mul_assoc]; have := Nat.le_mul_of_pos_right (10 ^ b) h10t; omega
    have ⟨q, hq, hqw, hql, allq⟩ := ih (b + (t + 1)) (H - t) U (card_image_le.trans htc) (by omega) hrm hUg
    have hsh (e m : ℕ) : sumDigits (10 ^ e * m) = sumDigits m := by simpa [sumDigits] using sb e m 0 (by positivity)
    let pu := ni (10 * q) t
    have hpe : pu = (10 ^ t - 1) + 10 ^ (t + 1) * q := by
      have hs := nc (10 * q) t; rw [Nat.mul_add, mul_one] at hs; rw [pow_succ]; grind
    have hpw : sumDigits pu = 9 * H := by
      dsimp [pu]; rw [ns, show 10 * q = 10 ^ 1 * q by ring, hsh, hqw]; omega
    have hps : pu < 10 ^ (H + (s + 1)) := by
      rw [show H + (s + 1) = (t + 1) + (H - t + s) by omega, pow_add, hpe]
      have := Nat.mul_le_mul_left (10 ^ (t + 1)) (show q + 1 ≤ 10 ^ (H - t + s) by omega); grind
    refine ⟨pu, by rw [hpe]; positivity, hpw, hps, fun w hw => ?_⟩
    have F := oc b (9 * H) w.1 (by omega)
    rw [← hpw] at F; have ⟨j, hj⟩ := fa F; rw [hpw] at hj
    by_cases hwin : pk w = t
    · have win := hwin ▸ (pkd w hw).2
      refine ⟨j + 1, ?_⟩
      rw [iterate_succ_apply', hj]
      have hs : z w + 10 ^ b + 10 ^ b * pu = z w + 10 ^ b * (pu + 1) := by ring
      have H1 : z w + 10 ^ b + sumDigits (z w) + (9 * (H - t) + 1) ≡ w.2 [MOD n] :=
        Nat.ModEq.add_left_cancel (Nat.ModEq.refl (9 * t)) (by grind)
      have hpa : sumDigits (pu + 1) = sumDigits q + 1 := by
        dsimp [pu]; rw [nc, hsh, Nat.add_comm (10 * q) 1, sl 1 q (by decide), Nat.add_comm]
      unfold f; rw [hs, sb b (pu + 1) (z w) (ex w hw).1, hpa, hqw, ← hs]
      convert H1.add_right (10 ^ b * pu) using 1; ring
    · have ⟨i, hi⟩ := allq _ (mem_image_of_mem mv (mem_filter.2 ⟨hw, hwin⟩))
      refine ⟨i + j, ?_⟩
      rw [iterate_add_apply, hj, show 10 ^ b * pu = gap + 10 ^ (b + (t + 1)) * q by rw [hpe, pow_add]; dsimp [gap]; ring]
      simpa only [mv, Nat.add_assoc] using hi

theorem OMA.solution : type_of% @OeisA100800.conjecture := by
  classical
  intro n hn0
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let k := 100 * (n + 1) ^ 2; let s := n * k + n * k; let H := n * s + 1
  let b := H + s + n + 2; let E := 9 * (b + (H + s))
  have lg : 20 * b < 10 ^ b := (show ∀ x, 2 ≤ x → 20 * x < 10 ^ x from fun x hx => by
    induction x, hx using Nat.le_induction with | base => decide | succ i _ ih => rw [pow_succ]; omega) b (by dsimp [b]; omega)
  have hc : (E + 1) * (n + 1) ≤ cp n k s := by
    change (E + 1) * (n + 1) ≤ s + (s - n * k) * k
    rw [show s - n * k = n * k by dsimp [s]; omega]; grind
  let S := (range (E + 1) ×ˢ range (n + 1)).filter fun w => n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2
  have ⟨p, hp, hpw, hpl, allp⟩ := cov hn k s b H S ((card_filter_le ..).trans (by simpa using hc))
    (by dsimp [H]; omega) (by dsimp [b] at lg ⊢; omega) (by intro w hw; grind)
  let A := 10 ^ b * p
  have hnA : n < A := lt_of_lt_of_le (by dsimp [b] at lg ⊢; omega) (Nat.le_mul_of_pos_right _ hp)
  have hgr (j : ℕ) : n + j ≤ f^[j] n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', f]
      have : 0 < sumDigits (f^[j] n) := (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 (by omega))).trans_le
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem _))
      omega
  have hex : ∃ j, A ≤ f^[j] n := ⟨A, by have := hgr A; omega⟩
  have hhit := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero => simp [hi] at hhit; omega
  | succ j =>
    have hpre : f^[j] n < A := lt_of_not_ge (Nat.find_min hex (by omega))
    rw [hi] at hhit
    let r := f^[j + 1] n - A
    have hj : f^[j + 1] n = r + A := (Nat.sub_add_cancel hhit).symm
    have hr : r ≤ E := by
      have := sle _ _ (show f^[j] n < 10 ^ (b + (H + s)) by rw [pow_add]; exact hpre.trans (Nat.mul_lt_mul_of_pos_left hpl (by positivity)))
      rw [iterate_succ_apply', f] at hj; dsimp [E] at *; omega
    have g9 := Nat.gcd_dvd_right n 9; have gn := Nat.gcd_dvd_left n 9
    have gA : n.gcd 9 ∣ A := dvd_mul_of_dvd_right
      (((((Nat.modEq_nine_digits_sum p).of_dvd g9).symm.dvd_iff (dvd_refl _)).1 (by change n.gcd 9 ∣ sumDigits p; rw [hpw]; exact dvd_mul_of_dvd_left g9 _))) _
    have hm9 (t : ℕ) : f^[t] n ≡ 2 ^ t * n [MOD 9] := by
      induction t with
      | zero => simp [Nat.ModEq]
      | succ t ih =>
        rw [iterate_succ_apply', Nat.pow_succ']
        have hf : f (f^[t] n) ≡ 2 * f^[t] n [MOD 9] := by simpa only [f, sumDigits, two_mul] using (Nat.modEq_nine_digits_sum _).symm.add_left _
        simpa only [mul_assoc] using hf.trans (ih.mul_left 2)
    have gr : n.gcd 9 ∣ r := (Nat.dvd_add_iff_left gA).2 <| hj ▸
      (((hm9 (j + 1)).of_dvd g9).dvd_iff (dvd_refl _)).2 (dvd_mul_of_dvd_right gn _)
    let u := n - A % n
    have gu : n.gcd 9 ∣ u := Nat.dvd_sub gn ((Nat.dvd_mod_iff gn).2 gA)
    have hu : n ∣ u + A := ⟨A / n + 1, by have := Nat.mod_add_div A n; have := Nat.mod_lt A hn; dsimp [u]; rw [Nat.mul_succ]; omega⟩
    have ⟨i, hi'⟩ := allp (r, u) (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by dsimp [u]; omega)⟩, gr, gu⟩)
    have hret : ∃ t, n ∣ f^[t + 1] n := ⟨i + j, by
      rw [Nat.add_assoc, iterate_add_apply, hj]
      exact Nat.modEq_zero_iff_dvd.1 (hi'.trans (Nat.modEq_zero_iff_dvd.2 hu))⟩
    unfold a; dsimp only; rw [dif_pos hret]; have := hgr (Nat.find hret + 1); omega
