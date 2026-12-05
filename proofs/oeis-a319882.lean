import OMAStatements.S_oeis_a319882

-- Credit: @l0rinc

/-!
# Fourth-power inversion signs modulo odd primes

This proves Zhi-Wei Sun’s conjecture in OEIS A319882. For primes
congruent to one modulo four, the proof counts fourth-power inversions
directly using the pairs of equal fourth powers. For primes congruent to three modulo
four, the folded fourth-power permutation has positive sign. Lifting its
values to ordinary residues introduces the even quadratic nonresidues.

The parity reduction and unfolding come from @i-kacba’s PR #118670.
The direct fourth-power count adapts @nijv’s A319480 proof (PR #83871).
@joaonevess proposed the folded-square step in PR #142561. Fedor Petrov proved the case
p ≡ 1 (mod 4) in https://mathoverflow.net/questions/335562.

The remaining case adapts @PrimordialAA’s A002143 proof to the split prime
at two and uses the signed Gauss sum from @Jakeybakeypants’s A329649 proof.
This identifies the quadratic excess with the literal reduced-form count.

Source: https://oeis.org/A319882
-/

namespace FourthPowerSign

private def Rz {p : ℕ} (x : ZMod p) : ℕ := min x.val (p - x.val)

private lemma neg_val_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  letI : NeZero x := ⟨hx⟩
  exact ZMod.val_neg_of_ne_zero x

private lemma Rz_neg {p : ℕ} [NeZero p] (x : ZMod p) : Rz (-x) = Rz x := by
  by_cases hx : x = 0
  · subst hx; simp [Rz]
  · simp only [Rz, neg_val_of_ne_zero hx]
    have hlt : x.val < p := x.val_lt
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    omega

private lemma Rz_pos_and_le {p : ℕ} [NeZero p] (hodd : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    1 ≤ Rz x ∧ Rz x ≤ (p - 1) / 2 := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  simp only [Rz]
  omega

private lemma Rz_natCast_of_le {p : ℕ} [NeZero p] {a : ℕ} (ha : a ≤ (p - 1) / 2) :
    Rz (a : ZMod p) = a := by
  have hp : 0 < p := NeZero.pos p
  have halt : a < p := by omega
  simp only [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt halt]
  omega

private lemma Rz_eq_iff {p : ℕ} [NeZero p] {x y : ZMod p} :
    Rz x = Rz y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hxlt : x.val < p := x.val_lt
    have hylt : y.val < p := y.val_lt
    simp only [Rz] at h
    have hcases : x.val = y.val ∨ (x.val ≠ 0 ∧ y.val ≠ 0 ∧ y.val = p - x.val) := by omega
    rcases hcases with heq | ⟨hx0, hy0, hsub⟩
    · left; exact ZMod.val_injective p heq
    · right
      have hyne : y ≠ 0 := fun h0 => hy0 (by simp [h0])
      apply ZMod.val_injective p
      rw [neg_val_of_ne_zero hyne]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact Rz_neg y

private lemma Rz_cast_eq_or_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    (Rz x : ZMod p) = x ∨ (Rz x : ZMod p) = -x := by
  simp only [Rz]
  by_cases h : x.val ≤ p - x.val
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right (le_of_not_ge h)]
    have hle : x.val ≤ p := le_of_lt x.val_lt
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma Rz_cast_sq {p : ℕ} [NeZero p] (x : ZMod p) :
    ((Rz x : ZMod p) ^ 2) = x ^ 2 := by
  rcases Rz_cast_eq_or_neg x with h | h
  · rw [h]
  · rw [h, neg_sq]

/-! ### Part 4: Case `p % 4 = 1` -/

private lemma Rz_add_lt_sub_iff {p : ℕ} [NeZero p] (hodd : p % 2 = 1)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (huv' : u + v ≠ 0) :
    Rz (v + u) < Rz (v - u) ↔ (decide (u.val ≤ (p - 1) / 2) ≠ decide (v.val ≤ (p - 1) / 2)) := by
  have hp : 0 < p := NeZero.pos p
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu ((ZMod.val_eq_zero u).mp h))
  have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv ((ZMod.val_eq_zero v).mp h))
  have hu_lt : u.val < p := u.val_lt
  have hv_lt : v.val < p := v.val_lt
  have hne : u.val ≠ v.val := fun h => huv (ZMod.val_injective p h)
  have hsum_ne : u.val + v.val ≠ p := by
    intro hsum
    apply huv'
    rw [← ZMod.val_eq_zero, ZMod.val_add, hsum, Nat.mod_self]
  have hval_add : (v + u).val = if v.val + u.val < p then v.val + u.val else v.val + u.val - p := by
    rw [ZMod.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hval_sub : (v - u).val = if u.val ≤ v.val then v.val - u.val else p + v.val - u.val := by
    rw [sub_eq_add_neg, ZMod.val_add, neg_val_of_ne_zero hu]
    split_ifs with h
    · have : v.val + (p - u.val) = (v.val - u.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : v.val + (p - u.val) = p + v.val - u.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  simp only [Rz, hval_add, hval_sub, ne_eq, decide_eq_decide]
  split_ifs <;> omega

private lemma four_pair_mod_four {a b c d ra rc : ℕ}
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) (hRne : ra ≠ rc)
    (τ : ℕ → ℕ) (hτa : τ a = b) (hτb : τ b = a) (hτc : τ c = d) (hτd : τ d = c)
    (Rsq : ℕ → ℕ) (hRa : Rsq a = ra) (hRb : Rsq b = ra) (hRc : Rsq c = rc) (hRd : Rsq d = rc) :
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    (F.filter (fun xy => τ xy.2 < τ xy.1)).card % 4 =
    (2 * (F.filter (fun xy => Rsq xy.2 < Rsq xy.1)).card) % 4 := by
  intro mk F
  have h12 : mk a c ≠ mk a d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h13 : mk a c ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h14 : mk a c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h23 : mk a d ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h24 : mk a d ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h34 : mk b c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have hcard_filter : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P],
      (F.filter P).card =
        (if P (mk a c) then 1 else 0) + (if P (mk a d) then 1 else 0) +
        (if P (mk b c) then 1 else 0) + (if P (mk b d) then 1 else 0) := by
    intro P _
    have hm1 : mk a c ∉ ({mk a d, mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h12, h13, h14]
    have hm2 : mk a d ∉ ({mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h23, h24]
    have hm3 : mk b c ∉ ({mk b d} : Finset (ℕ × ℕ)) := by simp [h34]
    rw [Finset.card_filter]
    dsimp only [F]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    omega
  rw [hcard_filter, hcard_filter]
  have hmk_ac : mk a c = (a, c) := Prod.ext (min_eq_left (le_of_lt hac)) (max_eq_right (le_of_lt hac))
  have hmk_ad : mk a d = (a, d) :=
    Prod.ext (min_eq_left (le_of_lt (lt_trans hac hcd))) (max_eq_right (le_of_lt (lt_trans hac hcd)))
  rw [hmk_ac, hmk_ad]
  rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt <;> rcases lt_or_gt_of_ne hbd with hbd_lt | hdb_lt
  · have hmk_bc : mk b c = (b, c) := Prod.ext (min_eq_left (le_of_lt hbc_lt)) (max_eq_right (le_of_lt hbc_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (d, b) := Prod.ext (min_eq_right (le_of_lt hdb_lt)) (max_eq_left (le_of_lt hdb_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega

private lemma inv_tau_eq_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (s : ZMod p) (hs : s ^ 2 = -1) :
    let m := (p - 1) / 2
    let t := (p - 1) / 4
    let I := Finset.Icc 1 m
    let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
    let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
    (T.filter (fun xy => τ xy.2 < τ xy.1)).card = t * t := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2
  set t := (p - 1) / 4
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  let ε : ℕ → Bool := fun x => decide ((s * (x : ZMod p)).val ≤ m)
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hε_τ : ∀ x, 1 ≤ x → x ≤ m → ε (τ x) = !ε x := by
    intro x h1 h2
    dsimp [ε, τ]
    have hxlt : x < p := by omega
    have hval_x : (x : ZMod p).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
    have hxne := hcast_ne x h1 h2
    have hval_negx : (-(x : ZMod p)).val = p - x := by rw [neg_val_of_ne_zero hxne, hval_x]
    by_cases hle : (s * (x : ZMod p)).val ≤ m
    · have hRz : Rz (s * (x : ZMod p)) = (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = -(x : ZMod p) := by
        rw [hRz, ZMod.natCast_zmod_val, ← mul_assoc, ← sq, hs, neg_one_mul]
      rw [hmul, hval_negx]
      have hgt : ¬ p - x ≤ m := by omega
      simp [hle, hgt]
    · have hlt_sx : (s * (x : ZMod p)).val < p := (s * (x : ZMod p)).val_lt
      have hRz : Rz (s * (x : ZMod p)) = p - (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hcast_Rz : (Rz (s * (x : ZMod p)) : ZMod p) = -(s * (x : ZMod p)) := by
        rw [hRz, Nat.cast_sub (le_of_lt hlt_sx), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = (x : ZMod p) := by
        rw [hcast_Rz, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg]
      rw [hmul, hval_x]
      simp [hle, h2]
  let I := Finset.Icc 1 m
  let Pset := I.filter (fun x => ε x = true)
  let Mset := I.filter (fun x => ε x = false)
  have hP_eq_M : Pset.card = Mset.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hε_τ x hx.1.1 hx.1.2, hx.2]; rfl⟩
    · intro x hx y hy hxy
      simp only [Pset, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      refine ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, ?_⟩, hτ_inv y hy.1.1 hy.1.2⟩
      rw [hε_τ y hy.1.1 hy.1.2, hy.2]; rfl
  have hP_plus_M : Pset.card + Mset.card = m := by
    have hdisj : Disjoint Pset Mset := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : Pset ∪ Mset = I := by
      ext x; simp only [Pset, Mset, Finset.mem_union, Finset.mem_filter]
      cases ε x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hP_card : Pset.card = t := by omega
  have hM_card : Mset.card = t := by omega
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  let T_eps := T.filter (fun xy => ε xy.1 ≠ ε xy.2)
  have compare (x y : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ m) (hy1 : 1 ≤ y) (hy2 : y ≤ m)
      (hlt : x < y) :
      (τ (min (x + y) (p - (x + y))) < τ (y - x)) ↔ ε x ≠ ε y := by
    set u : ZMod p := s * (x : ZMod p)
    set v : ZMod p := s * (y : ZMod p)
    have h1 : τ (y - x) = Rz (v - u) := by
      dsimp [τ, u, v]; rw [Nat.cast_sub (le_of_lt hlt), mul_sub]
    have h2 : τ (min (x + y) (p - (x + y))) = Rz (v + u) := by
      have hsum_lt : x + y < p := by omega
      have hmin_eq : min (x + y) (p - (x + y)) = Rz ((x + y : ℕ) : ZMod p) := by
        rw [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
      dsimp [τ, u, v]; rw [hmin_eq]
      rcases Rz_cast_eq_or_neg ((x + y : ℕ) : ZMod p) with h | h
      · rw [h, Nat.cast_add, mul_add, add_comm]
      · rw [h, mul_neg, Rz_neg, Nat.cast_add, mul_add, add_comm]
    rw [h1, h2]
    have hu_ne : u ≠ 0 := mul_ne_zero hs_ne (hcast_ne x hx1 hx2)
    have hv_ne : v ≠ 0 := mul_ne_zero hs_ne (hcast_ne y hy1 hy2)
    have huv : u ≠ v := by
      intro h
      have hxy_z : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ hs_ne h
      have hval := congrArg ZMod.val hxy_z
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have huv' : u + v ≠ 0 := by
      intro h
      have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by
        apply mul_left_cancel₀ hs_ne
        rw [mul_zero, Nat.cast_add, mul_add]; exact h
      have hdvd := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [Rz_add_lt_sub_iff hodd hu_ne hv_ne huv huv']
  have hinv_eq_eps : T_inv.card = T_eps.card := by
    symm
    apply Finset.card_bij (fun xy _ => (xy.2 - xy.1, min (xy.1 + xy.2) (p - (xy.1 + xy.2))))
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, heps⟩
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      exact (compare x y hx1 hx2 hy1 hy2 hlt).mpr heps
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro ⟨X, Y⟩ hXY
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hXY
      rcases hXY with ⟨⟨⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩, hXYlt⟩, hτlt⟩
      let x := if X % 2 = Y % 2 then (Y - X) / 2 else (p - Y - X) / 2
      let y := if X % 2 = Y % 2 then (Y + X) / 2 else (p - Y + X) / 2
      have hx1 : 1 ≤ x := by dsimp [x]; split_ifs <;> omega
      have hx2 : x ≤ m := by dsimp [x]; split_ifs <;> omega
      have hy1 : 1 ≤ y := by dsimp [y]; split_ifs <;> omega
      have hy2 : y ≤ m := by dsimp [y]; split_ifs <;> omega
      have hlt : x < y := by dsimp [x, y]; split_ifs <;> omega
      have hΦ1 : y - x = X := by dsimp [x, y]; split_ifs <;> omega
      have hΦ2 : min (x + y) (p - (x + y)) = Y := by dsimp [x, y]; split_ifs <;> omega
      refine ⟨(x, y), ?_, Prod.ext hΦ1 hΦ2⟩
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, ?_⟩
      rw [← hΦ1, ← hΦ2] at hτlt
      exact (compare x y hx1 hx2 hy1 hy2 hlt).mp hτlt
  have heps_card : T_eps.card = t * t := by
    have hpm : Pset.card * Mset.card = t * t := by rw [hP_card, hM_card]
    rw [← hpm, ← Finset.card_product]
    symm
    apply Finset.card_bij (fun uv _ => (min uv.1 uv.2, max uv.1 uv.2))
    · intro ⟨u, v⟩ huv
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at huv
      have hne : u ≠ v := by intro h; rw [h, huv.2.2] at huv; exact Bool.noConfusion huv.1.2
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        exact ⟨⟨⟨huv.1.1, huv.2.1⟩, h⟩, by rw [huv.1.2, huv.2.2]; decide⟩
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        exact ⟨⟨⟨huv.2.1, huv.1.1⟩, h⟩, by rw [huv.2.2, huv.1.2]; decide⟩
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      have hne1 : u1 ≠ v1 := by intro h; rw [h, h1.2.2] at h1; exact Bool.noConfusion h1.1.2
      have hne2 : u2 ≠ v2 := by intro h; rw [h, h2.2.2] at h2; exact Bool.noConfusion h2.1.2
      rcases lt_or_gt_of_ne hne1 with ha | ha <;> rcases lt_or_gt_of_ne hne2 with hb | hb
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        exact Prod.ext heq.1 heq.2
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        rw [← heq.1, h1.1.2] at h2; exact Bool.noConfusion h2.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        rw [heq.1, h2.1.2] at h1; exact Bool.noConfusion h1.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hlt⟩, heps⟩
      cases hεx : ε x <;> cases hεy : ε y
      · rw [hεx, hεy] at heps; exact absurd rfl heps
      · refine ⟨(y, x), ?_, Prod.ext (min_eq_right (le_of_lt hlt)) (max_eq_left (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hy, hεy⟩, ⟨hx, hεx⟩⟩
      · refine ⟨(x, y), ?_, Prod.ext (min_eq_left (le_of_lt hlt)) (max_eq_right (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx, hεx⟩, ⟨hy, hεy⟩⟩
      · rw [hεx, hεy] at heps; exact absurd rfl heps
  exact hinv_eq_eps.trans heps_card

private lemma case_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    OMA.S_oeis_a319882.t p % 2 = ((p + 1) / 8) % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2 with hm_def
  set t := (p - 1) / 4 with ht_def
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have ht_pos : 0 < t := by have := hp.two_le; omega
  -- 1. Choose s : ZMod p with s^2 = -1
  obtain ⟨s, hs'⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs : s ^ 2 = -1 := by rw [sq, ← hs']
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have : Fact (2 < p) := ⟨by omega⟩
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := ZMod.neg_one_ne_one.symm
  -- Helper: nonzero cast for x ∈ [1, m]
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 2. Define involution τ
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hτ_ne : ∀ x, 1 ≤ x → x ≤ m → τ x ≠ x := by
    intro x h1 h2 heq
    have hR : Rz (s * (x : ZMod p)) = Rz (x : ZMod p) := by
      rw [Rz_natCast_of_le h2]; exact heq
    rw [Rz_eq_iff] at hR
    have hxne := hcast_ne x h1 h2
    rcases hR with h | h
    · have hs1 : s = 1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, one_pow] at hs
      exact h1_ne_neg1 hs
    · have hs1 : s = -1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, neg_one_sq] at hs
      exact h1_ne_neg1 hs
  have fourth_as_square (z : ZMod p) : (z ^ 2) ^ 2 = z ^ 4 := by ring
  have hτ_fourth : ∀ x, τ x ^ 4 % p = x ^ 4 % p := by
    intro x
    simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ← fourth_as_square]
    dsimp [τ]
    rw [Rz_cast_sq, mul_pow, hs, neg_one_mul, neg_sq]
  have hfourth_eq : ∀ x y, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m →
      (x ^ 4 % p = y ^ 4 % p ↔ y = x ∨ y = τ x) := by
    intro x y hx1 hx2 hy1 hy2
    constructor
    · intro h
      simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ← fourth_as_square] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hsq | hneg
      · left
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        have hR : Rz (x : ZMod p) = Rz (y : ZMod p) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hx2, Rz_natCast_of_le hy2] at hR
        exact hR.symm
      · right
        have hsq2 : (y : ZMod p) ^ 2 = (s * (x : ZMod p)) ^ 2 := by
          rw [mul_pow, hs, neg_one_mul]; exact neg_eq_iff_eq_neg.mp hneg.symm
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
        have hR : Rz (y : ZMod p) = Rz (s * (x : ZMod p)) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hy2] at hR
        exact hR
    · rintro (rfl | rfl)
      · rfl
      · exact (hτ_fourth x).symm
  -- 3. inv(τ) = t * t (via standalone lemma)
  let I := Finset.Icc 1 m
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  have hinv_card : T_inv.card = t * t := inv_tau_eq_sq hp hp4 s hs
  -- 4. Orbit decomposition: T_inv.card = t + T_inv_diff.card, and T_inv_diff.card ≡ 2 * OMA.S_oeis_a319882.t p (mod 4)
  let A := I.filter (fun x => x < τ x)
  let B := I.filter (fun x => τ x < x)
  have hA_eq_B : A.card = B.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hτ_inv x hx.1.1 hx.1.2]; exact hx.2⟩
    · intro x hx y hy hxy
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      exact ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, by rw [hτ_inv y hy.1.1 hy.1.2]; exact hy.2⟩,
        hτ_inv y hy.1.1 hy.1.2⟩
  have hA_plus_B : A.card + B.card = m := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : A ∪ B = I := by
      ext x; simp only [A, B, I, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne (hτ_ne x h.1 h.2) with hlt | hgt
        · right; exact ⟨h, hlt⟩
        · left; exact ⟨h, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hA_card : A.card = t := by omega
  let orb : ℕ → ℕ := fun x => min x (τ x)
  have horb_mem : ∀ x, 1 ≤ x → x ≤ m → orb x ∈ A := by
    intro x h1 h2
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc, orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
      exact ⟨hτ_mem x h1 h2, hlt⟩
    · rw [min_eq_left (le_of_lt hgt)]
      exact ⟨⟨h1, h2⟩, hgt⟩
  have horb_eq : ∀ x, 1 ≤ x → x ≤ m → x = orb x ∨ x = τ (orb x) := by
    intro x h1 h2
    dsimp [orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · right; rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
    · left; rw [min_eq_left (le_of_lt hgt)]
  have horb_of_A : ∀ a ∈ A, orb a = a ∧ orb (τ a) = a := by
    intro a ha
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
    constructor
    · simp [orb, le_of_lt ha.2]
    · simp [orb, hτ_inv a ha.1.1 ha.1.2, le_of_lt ha.2]
  -- Split T_inv into same-orbit (size t) and diff-orbit
  let T_inv_same := T_inv.filter (fun xy => orb xy.1 = orb xy.2)
  let T_inv_diff := T_inv.filter (fun xy => orb xy.1 ≠ orb xy.2)
  have hT_inv_split : T_inv.card = T_inv_same.card + T_inv_diff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext xy; simp only [T_inv_same, T_inv_diff, Finset.mem_union, Finset.mem_filter]
      by_cases h : orb xy.1 = orb xy.2 <;> simp [h]
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsame_card : T_inv_same.card = t := by
    rw [← hA_card]
    symm
    apply Finset.card_bij (fun a _ => (a, τ a))
    · intro a ha
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨ha.1, hτ_mem a ha.1.1 ha.1.2⟩, ha.2⟩, ?_⟩, ?_⟩
      · rw [hτ_inv a ha.1.1 ha.1.2]; exact ha.2
      · have hA_mem : a ∈ A := by simp [A, I, ha]
        rw [(horb_of_A a hA_mem).1, (horb_of_A a hA_mem).2]
    · intro a _ b _ hab; exact (Prod.mk.inj hab).1
    · intro ⟨x, y⟩ hxy
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, _⟩, horb⟩
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← horb] at hy_or
      rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
      · omega
      · refine ⟨x, ?_, Prod.ext rfl (by rw [← hx] at hy; exact hy.symm)⟩
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx1, hx2⟩, by rw [← hx] at hy; omega⟩
      · have hA_ox := horb_mem x hx1 hx2
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hA_ox
        omega
      · omega
  -- Define T_N (with OMA.S_oeis_a319882.t p = T_N.card) and fiber map onto T_A
  let T_N := T.filter (fun xy => xy.2 ^ 4 % p < xy.1 ^ 4 % p)
  have hN_card : OMA.S_oeis_a319882.t p = T_N.card := by
    unfold OMA.S_oeis_a319882.t
    congr 1; ext xy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    tauto
  let T_A := (A ×ˢ A).filter (fun ac => ac.1 < ac.2)
  let fpair : ℕ × ℕ → ℕ × ℕ := fun xy => (min (orb xy.1) (orb xy.2), max (orb xy.1) (orb xy.2))
  have hmaps_inv : ∀ xy ∈ T_inv_diff, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_inv_diff, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, _⟩, _⟩, hne⟩
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  have hmaps_N : ∀ xy ∈ T_N, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hRlt⟩
    have hne : orb x ≠ orb y := by
      intro heq
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← heq] at hy_or
      have hReq : x ^ 4 % p = y ^ 4 % p := by
        rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
        · rw [hx, hy]
        · rw [hx, hy, hτ_fourth]
        · rw [hx, hy, hτ_fourth]
        · rw [hx, hy]
      omega
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_inv] at hT_inv_split
  have hN_sum : OMA.S_oeis_a319882.t p = ∑ ac ∈ T_A, (T_N.filter (fun xy => fpair xy = ac)).card := by
    rw [hN_card, Finset.card_eq_sum_card_fiberwise hmaps_N]
  -- Compare fibers mod 4 for each (a, c) ∈ T_A!
  have hfiber_mod : ∀ ac ∈ T_A,
      (T_inv_diff.filter (fun xy => fpair xy = ac)).card % 4 =
      (2 * (T_N.filter (fun xy => fpair xy = ac)).card) % 4 := by
    intro ⟨a, c⟩ hac
    simp only [T_A, A, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hac
    rcases hac with ⟨⟨⟨⟨ha1, ha2⟩, hab⟩, ⟨⟨hc1, hc2⟩, hcd⟩⟩, hac_lt⟩
    set b := τ a
    set d := τ c
    have hb_mem := hτ_mem a ha1 ha2
    have hd_mem := hτ_mem c hc1 hc2
    have hτa : τ a = b := rfl
    have hτc : τ c = d := rfl
    have hτb : τ b = a := hτ_inv a ha1 ha2
    have hτd : τ d = c := hτ_inv c hc1 hc2
    have hA_a : a ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ha1, ha2⟩, hab⟩
    have hA_c : c ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hc1, hc2⟩, hcd⟩
    have horb_a : orb a = a := (horb_of_A a hA_a).1
    have horb_b : orb b = a := (horb_of_A a hA_a).2
    have horb_c : orb c = c := (horb_of_A c hA_c).1
    have horb_d : orb d = c := (horb_of_A c hA_c).2
    have hbc : b ≠ c := by
      intro h; have := congrArg orb h; rw [horb_b, horb_c] at this; omega
    have hbd : b ≠ d := by
      intro h; have := congrArg orb h; rw [horb_b, horb_d] at this; omega
    have hRne : a ^ 4 % p ≠ c ^ 4 % p := by
      intro h
      rw [hfourth_eq a c ha1 ha2 hc1 hc2] at h
      rcases h with h | h <;> omega
    have hRb : b ^ 4 % p = a ^ 4 % p := hτ_fourth a
    have hRd : d ^ 4 % p = c ^ 4 % p := hτ_fourth c
    -- Explicit 4-element fiber F = {mk a c, mk a d, mk b c, mk b d}
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    have hF_eq : T.filter (fun xy => fpair xy = (a, c)) = F := by
      ext ⟨x, y⟩
      simp only [F, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hfp⟩
        dsimp [fpair] at hfp
        have hox_oy : (orb x = a ∧ orb y = c) ∨ (orb x = c ∧ orb y = a) := by
          rcases le_total (orb x) (orb y) with h | h
          · rw [min_eq_left h, max_eq_right h] at hfp; left; exact Prod.mk.inj hfp
          · rw [min_eq_right h, max_eq_left h] at hfp
            right; exact ⟨(Prod.mk.inj hfp).2, (Prod.mk.inj hfp).1⟩
        have hx_or := horb_eq x hx1 hx2
        have hy_or := horb_eq y hy1 hy2
        rcases hox_oy with ⟨hox, hoy⟩ | ⟨hox, hoy⟩
        · rw [hox, hτa] at hx_or; rw [hoy, hτc] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · rw [hox, hτc] at hx_or; rw [hoy, hτa] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      · rintro (h | h | h | h) <;> (have h' := Prod.mk.inj h; rcases h' with ⟨rfl, rfl⟩)
        · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt),
            horb_a, horb_c]
        · have had : a < d := lt_trans hac_lt hcd
          refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt had), max_eq_right (le_of_lt had),
            horb_a, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbc with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_c, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_c, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbd with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_d, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
    have hinv_F : T_inv_diff.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => τ xy.2 < τ xy.1) := by
      rw [← hF_eq]
      ext xy
      simp only [T_inv_diff, T_inv, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hT, hτ⟩, _⟩, hfp⟩; exact ⟨⟨hT, hfp⟩, hτ⟩
      · rintro ⟨⟨hT, hfp⟩, hτ⟩
        have hne : orb xy.1 ≠ orb xy.2 := by
          intro h; dsimp [fpair] at hfp; rw [h, min_self, max_self] at hfp
          have := Prod.mk.inj hfp; omega
        exact ⟨⟨⟨hT, hτ⟩, hne⟩, hfp⟩
    have hN_F : T_N.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => xy.2 ^ 4 % p < xy.1 ^ 4 % p) := by
      rw [← hF_eq]
      ext xy
      simp only [T_N, Finset.mem_filter]
      exact ⟨fun ⟨⟨hT, hR⟩, hfp⟩ => ⟨⟨hT, hfp⟩, hR⟩, fun ⟨⟨hT, hfp⟩, hR⟩ => ⟨⟨hT, hR⟩, hfp⟩⟩
    rw [hinv_F, hN_F]
    exact four_pair_mod_four hab hcd hac_lt hbc hbd hRne τ hτa hτb hτc hτd
      (fun u => u ^ 4 % p) rfl hRb rfl hRd
  -- Sum mod 4 and conclude!
  have hsum_mod : (∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card) % 4 =
      (2 * OMA.S_oeis_a319882.t p) % 4 := by
    rw [hN_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl hfiber_mod
  rw [hinv_card, hsame_card] at hT_inv_split
  set S := ∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card
  have hS_eq : t * t = t + S := hT_inv_split
  have hsq := Nat.mul_mod t t 4
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h <;>
    (rw [h] at hsq; omega)

end FourthPowerSign

section

/-!
For p ≡ 3 mod 4, the folded fourth-power permutation has positive sign.
Unfolding adds one inversion for every later index of a nonresidue, modulo
two. The resulting count of even nonresidues is evaluated by splitting the
quadratic excess into even and odd residues. Only the class-number
identification of the excess is needed in the p ≡ 7 mod 8 case.
-/

open Finset Equiv Function
open OMA.S_oeis_a319882 (t h)

namespace A319882Parity

def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

theorem rep_le (a p : ℕ) (hp : p % 2 = 1) : R a p ≤ (p - 1) / 2 := by
  unfold R
  have hm := Nat.mod_lt a (show 0 < p by omega)
  omega

theorem rep_sign (a p : ℕ) [Fact p.Prime] :
    (R a p : ZMod p) = (a : ZMod p) ∨ (R a p : ZMod p) = -(a : ZMod p) := by
  have hm : ((a % p : ℕ) : ZMod p) = a := (ZMod.natCast_mod a p)
  unfold R
  by_cases h : a % p ≤ p - a % p
  · exact Or.inl (by rw [min_eq_left h, hm])
  · right
    rw [min_eq_right (by omega : p - a % p ≤ a % p),
      Nat.cast_sub ((Nat.mod_lt a (Fact.out : p.Prime).pos).le), ZMod.natCast_self, hm, zero_sub]

theorem reps_unique {p a b : ℕ} (hp : 0 < p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2)
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p)) : a = b := by
  rcases h with h | h
  · simpa [ZMod.val_natCast_of_lt (show a < p by omega),
      ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val h
  · have hz : ((a + b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    by_contra hne
    have hsum : 0 < a + b := by omega
    have := Nat.le_of_dvd hsum hd
    omega

theorem rep_pos {p a : ℕ} [Fact p.Prime] (h : (a : ZMod p) ≠ 0) : 0 < R a p := by
  by_contra! hn
  have hz : R a p = 0 := by omega
  rcases rep_sign a p with h' | h'
  · exact h (by simpa [hz] using h'.symm)
  · exact h (by simpa [hz] using h'.symm)

theorem fin_cast_ne_zero {p : ℕ} (hp : 0 < p) (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (Nat.succ_pos i.val) hd
  omega

theorem odd_of_fin {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) : p % 2 = 1 := by
  have hi := i.isLt
  rcases (Fact.out : p.Prime).eq_two_or_odd with he | ho
  · omega
  · exact ho

def squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    Fin ((p - 1) / 2) :=
  ⟨R ((i.val + 1) ^ 2) p - 1, by
    have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
    have hle := rep_le ((i.val + 1) ^ 2) p (odd_of_fin i)
    omega⟩

theorem succ_squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep i).val + 1 = R ((i.val + 1) ^ 2) p := by
  have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
  change _ - 1 + 1 = _
  omega

theorem squareRep_injective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Injective (squareRep (p := p)) := by
  intro i j hij
  have hrep : R ((i.val + 1) ^ 2) p = R ((j.val + 1) ^ 2) p := by
    rw [← succ_squareRep i, ← succ_squareRep j, hij]
  have hsign :
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = ((j.val + 1 : ℕ) : ZMod p) ^ 2 ∨
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = -(((j.val + 1 : ℕ) : ZMod p) ^ 2) := by
    rcases rep_sign ((i.val + 1) ^ 2) p with h | h <;>
      rcases rep_sign ((j.val + 1) ^ 2) p with k | k <;>
      rw [hrep] at h <;>
      simp only [Nat.cast_pow] at h k <;>
      first | exact Or.inl (h.symm.trans k) | exact Or.inr (h.symm.trans k)
            | exact Or.inl (neg_injective (h.symm.trans k))
            | exact Or.inr (neg_eq_iff_eq_neg.mp (h.symm.trans k))
  have hrep' : i.val + 1 = j.val + 1 := by
    apply reps_unique (Fact.out : p.Prime).pos (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)
    rcases hsign with h | h
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    · exfalso
      apply (ZMod.exists_sq_eq_neg_one_iff.not.mpr (not_not.mpr hp))
      have hj := fin_cast_ne_zero (Fact.out : p.Prime).pos j
      refine ⟨((i.val + 1 : ℕ) : ZMod p) / ((j.val + 1 : ℕ) : ZMod p), ?_⟩
      rw [← pow_two, div_pow, h, neg_div, div_self (pow_ne_zero _ hj)]
  exact Fin.ext (Nat.succ.inj hrep')

theorem rep_square_square {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep (squareRep i)).val + 1 = R ((i.val + 1) ^ 4) p := by
  rw [succ_squareRep, succ_squareRep]
  apply reps_unique (Fact.out : p.Prime).pos (rep_le _ _ (odd_of_fin i)) (rep_le _ _ (odd_of_fin i))
  have h := rep_sign (R ((i.val + 1) ^ 2) p ^ 2) p
  have k := rep_sign ((i.val + 1) ^ 4) p
  have hk : ((R ((i.val + 1) ^ 2) p ^ 2 : ℕ) : ZMod p) =
      ((((i.val + 1) ^ 4 : ℕ)) : ZMod p) := by
    rw [Nat.cast_pow]
    rcases rep_sign ((i.val + 1) ^ 2) p with u | u <;>
      rw [u, Nat.cast_pow, Nat.cast_pow] <;> ring
  rw [hk] at h
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k.symm)
  · exact Or.inr (h.trans (by simpa using congrArg Neg.neg k.symm))
  · exact Or.inr (h.trans (congrArg Neg.neg k.symm))
  · exact Or.inl (h.trans k.symm)

def invPairs (I : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ I).filter (fun xy => xy.1 < xy.2 ∧ f xy.2 < f xy.1)

def indices (p : ℕ) : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)

def fourth (p x : ℕ) : ℕ := R (x ^ 4) p

theorem cast_ne_zero_of_mem {p x : ℕ} (hx : x ∈ indices p) : (x : ZMod p) ≠ 0 := by
  intro hz
  simp only [indices, Finset.mem_Icc] at hx
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (show 0 < x by omega) hd
  omega

/-- The ordinary fourth-power residue. -/
def rawFourth (p x : ℕ) : ℕ := x ^ 4 % p

def labelInv {m : ℕ} (L : Fin m → ℕ) : Finset (Σ _ : Fin m, Fin m) :=
  (Equiv.Perm.finPairsLT m).filter (fun a => L a.1 < L a.2)

def labelSign {m : ℕ} (L : Fin m → ℕ) : ℤˣ :=
  ∏ a ∈ Equiv.Perm.finPairsLT m, if L a.1 < L a.2 then -1 else 1

theorem labelSign_pow {m : ℕ} (L : Fin m → ℕ) :
    labelSign L = (-1 : ℤˣ) ^ (labelInv L).card := by
  simp [labelSign, labelInv, Finset.prod_ite]

theorem labelSign_perm {m : ℕ} {L : Fin m → ℕ} (hL : Injective L) (e : Equiv.Perm (Fin m)) :
    labelSign (fun x => L (e x)) = labelSign L * Equiv.Perm.signAux e := by
  let s := Equiv.Perm.finPairsLT m
  calc
    (∏ a ∈ s, if L (e a.1) < L (e a.2) then (-1 : ℤˣ) else 1) =
        ∏ a ∈ s, (if L (Equiv.Perm.signBijAux e a).1 < L (Equiv.Perm.signBijAux e a).2 then -1 else 1) *
          (if e a.1 ≤ e a.2 then -1 else 1) := by
      apply Finset.prod_congr rfl
      rintro ⟨a, b⟩ hab
      have hab' := Equiv.Perm.mem_finPairsLT.mp hab
      have hne := e.injective.ne hab'.ne
      have hLne := hL.ne hne
      by_cases he : e b < e a
      · simp [Equiv.Perm.signBijAux, he, he.not_ge]
      · have h' : e a < e b := lt_of_le_of_ne (le_of_not_gt he) hne.symm
        rcases lt_or_gt_of_ne hLne with ht | ht <;>
          simp [Equiv.Perm.signBijAux, he, h'.le, ht, ht.not_gt]
    _ = labelSign L * Equiv.Perm.signAux e := by
      rw [Finset.prod_mul_distrib]
      congr 1
      unfold labelSign
      exact Finset.prod_nbij (Equiv.Perm.signBijAux e) Equiv.Perm.signBijAux_mem
        Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj (fun _ _ => rfl)

theorem labelInv_indices {p : ℕ} (L : ℕ → ℕ) :
    (labelInv (fun i : Fin ((p - 1) / 2) => L (i.val + 1))).card = (invPairs (indices p) L).card := by
  let m := (p - 1) / 2
  refine Finset.card_nbij (fun a : Σ _ : Fin m, Fin m => (a.2.val + 1, a.1.val + 1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have h' : j < i ∧ L (i.val + 1) < L (j.val + 1) := by
      simpa [labelInv, Equiv.Perm.mem_finPairsLT] using h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, Nat.succ_le_of_lt j.isLt⟩, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩⟩,
      Nat.succ_lt_succ h'.1, h'.2⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    exact Sigma.ext (Fin.ext (by simpa using congrArg Prod.snd h))
      (heq_of_eq (Fin.ext (by simpa using congrArg Prod.fst h)))
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hij, hr⟩ := h
    let i' : Fin m := ⟨i - 1, by dsimp [m]; omega⟩
    let j' : Fin m := ⟨j - 1, by dsimp [m]; omega⟩
    have hi'' : i'.val + 1 = i := by dsimp [i']; omega
    have hj'' : j'.val + 1 = j := by dsimp [j']; omega
    refine ⟨⟨j', i'⟩, ?_, Prod.ext hi'' hj''⟩
    simp only [Finset.mem_coe, labelInv, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    exact ⟨by change i'.val < j'.val; omega, by simpa only [hi'', hj''] using hr⟩

def chi (p x : ℕ) : ℤ := jacobiSym (x : ℤ) p

theorem chi_field {p x : ℕ} [Fact p.Prime] :
    chi p x = quadraticChar (ZMod p) (x : ZMod p) := by
  simp [chi, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]

theorem chi_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 :=
  (quadraticChar_neg_one_iff_not_isSquare).mpr (fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp)

def unfoldValue (p x : ℕ) : ℕ := if chi p x = -1 then p - x else x

theorem unfold_inv_iff {p a b : ℕ} (ha : a ∈ indices p) (hb : b ∈ indices p)
    (hab : a < b) : unfoldValue p b < unfoldValue p a ↔ chi p a = -1 := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  unfold unfoldValue
  split_ifs <;> omega

theorem unfold_injective {p : ℕ} : Set.InjOn (unfoldValue p) (indices p : Set ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  unfold unfoldValue at h
  split_ifs at h <;> omega

theorem raw_eq_unfold {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {x : ℕ}
    (hx : x ∈ indices p) : rawFourth p x = unfoldValue p (fourth p x) := by
  have hpp := (Fact.out : p.Prime).pos
  have ho : p % 2 = 1 := by omega
  let a := fourth p x
  let u := (x : ZMod p) ^ 4
  have hu : u ≠ 0 := pow_ne_zero _ (cast_ne_zero_of_mem hx)
  have hs : IsSquare u := by
    refine ⟨(x : ZMod p) ^ 2, ?_⟩
    change (x : ZMod p) ^ 4 = (x : ZMod p) ^ 2 * (x : ZMod p) ^ 2
    ring
  have hc : quadraticChar (ZMod p) u = 1 := (quadraticChar_one_iff_isSquare hu).mpr hs
  have hle := rep_le (x ^ 4) p ho
  change a ≤ (p - 1) / 2 at hle
  have hval : u.val = rawFourth p x := by
    change ((x : ZMod p) ^ 4).val = _
    rw [← Nat.cast_pow, ZMod.val_natCast]
    rfl
  have hsign := rep_sign (x ^ 4) p
  simp only [Nat.cast_pow] at hsign
  change (a : ZMod p) = u ∨ (a : ZMod p) = -u at hsign
  rcases hsign with h | h
  · have hchi : chi p a ≠ -1 := by rw [chi_field, h, hc]; norm_num
    rw [← hval, unfoldValue, if_neg hchi, ← h, ZMod.val_natCast_of_lt (by omega)]
  · have hchi : chi p a = -1 := by
      rw [chi_field, h, ← neg_one_mul, map_mul, chi_neg_one hp, hc, mul_one]
    have hcast : ((p - a : ℕ) : ZMod p) = u := by
      rw [Nat.cast_sub (show a ≤ p by omega), ZMod.natCast_self, zero_sub, h, neg_neg]
    have hap : a ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      exact hu (by simpa using h.symm)
    rw [← hval, unfoldValue, if_pos hchi, ← hcast, ZMod.val_natCast_of_lt (by omega)]

theorem raw_fourth_parity {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    t p % 2 = (invPairs (indices p) (unfoldValue p)).card % 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := (p - 1) / 2
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective squareRep
    (Finite.injective_iff_bijective.mp (squareRep_injective h4))
  let L (i : Fin m) := unfoldValue p (i.val + 1)
  have hmem (i : Fin m) : i.val + 1 ∈ indices p :=
    Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩
  have hinj : Injective L := by
    intro i j h
    have hv := unfold_injective (Finset.mem_coe.mpr (hmem i)) (Finset.mem_coe.mpr (hmem j)) h
    exact Fin.ext (Nat.succ.inj hv)
  have he (i : Fin m) : L ((e * e) i) = rawFourth p (i.val + 1) := by
    have hv : ((e * e) i).val + 1 = fourth p (i.val + 1) := rep_square_square i
    change unfoldValue p (((e * e) i).val + 1) = _
    rw [hv, ← raw_eq_unfold h4 (hmem i)]
  have hs := labelSign_perm hinj (e * e)
  rw [Equiv.Perm.signAux_mul, Int.units_mul_self, mul_one] at hs
  rw [show (fun x => L ((e * e) x)) = (fun i : Fin m => rawFourth p (i.val + 1)) from funext he,
    labelSign_pow, labelSign_pow, labelInv_indices, labelInv_indices] at hs
  change (-1 : ℤˣ) ^ t p = (-1) ^ (invPairs (indices p) (unfoldValue p)).card at hs
  rw [Int.units_pow_eq_pow_mod_two (-1) (t p),
    Int.units_pow_eq_pow_mod_two (-1) (invPairs (indices p) (unfoldValue p)).card] at hs
  rcases (show t p % 2 = 0 ∨ t p % 2 = 1 by omega) with h | h <;>
    rcases (show (invPairs (indices p) (unfoldValue p)).card % 2 = 0 ∨
      (invPairs (indices p) (unfoldValue p)).card % 2 = 1 by omega) with h' | h' <;>
    first | omega | norm_num [h, h'] at hs

def evenNonresidues (p : ℕ) : Finset ℕ :=
  (indices p).filter (fun x => x % 2 = 0 ∧ chi p x = -1)

theorem unfolded_count {p : ℕ} (hp : p % 4 = 3) :
    (invPairs (indices p) (unfoldValue p)).card % 2 = (evenNonresidues p).card % 2 := by
  let I := indices p
  let N := I.filter fun x => chi p x = -1
  let P := invPairs I (unfoldValue p)
  have hsem (x y : ℕ) : (x, y) ∈ P ↔ x ∈ N ∧ y ∈ I ∧ x < y := by
    simp only [P, invPairs, N, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hv⟩
      exact ⟨⟨hx, (unfold_inv_iff hx hy hxy).mp hv⟩, hy, hxy⟩
    · rintro ⟨⟨hx, hn⟩, hy, hxy⟩
      exact ⟨⟨hx, hy⟩, hxy, (unfold_inv_iff hx hy hxy).mpr hn⟩
  have hmaps : ∀ xy ∈ P, xy.1 ∈ N := by
    rintro ⟨x, y⟩ h
    exact ((hsem x y).mp h).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber (x : ℕ) (hx : x ∈ N) : (P.filter (fun xy => xy.1 = x)).card = (p - 1) / 2 - x := by
    have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
    rw [← show (Finset.Ioc x ((p - 1) / 2)).card = (p - 1) / 2 - x by simp]
    apply Finset.card_nbij' Prod.snd (fun y => (x, y))
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hab ⊢
      obtain ⟨⟨_, hb, hlt⟩, rfl⟩ := hab
      exact ⟨hlt, (Finset.mem_Icc.mp hb).2⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hy ⊢
      exact ⟨⟨hx, Finset.mem_Icc.mpr ⟨by omega, hy.2⟩, hy.1⟩, True.intro⟩
    · rintro ⟨a, b⟩ h
      exact Prod.ext (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2.symm rfl
    · intro y _; rfl
  change P.card % 2 = _
  rw [show P.card = (∑ x ∈ N, ((p - 1) / 2 - x)) from hsum.trans (Finset.sum_congr rfl hfiber)]
  rw [Finset.sum_nat_mod]
  have hs : (∑ x ∈ N, (((p - 1) / 2 - x) % 2)) = (evenNonresidues p).card := by
    have he : evenNonresidues p = N.filter (fun x => x % 2 = 0) := by
      ext x
      simp only [evenNonresidues, N, I, Finset.mem_filter]
      tauto
    calc
      _ = ∑ x ∈ N, (if x % 2 = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
        split_ifs <;> omega
      _ = _ := by rw [he, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp
  rw [hs]

def low (p : ℕ) : Finset ℕ := Icc 1 (((p - 1) / 2) / 2)

def high (p : ℕ) : Finset ℕ := Ioc (((p - 1) / 2) / 2) ((p - 1) / 2)

def evens (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 = 0)

def odds (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 ≠ 0)

theorem double_maps (p : ℕ) : Set.BijOn (fun x : ℕ => 2 * x)
    (low p : Set ℕ) (evens p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, low, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ y _ h
    change 2 * x = 2 * y at h
    omega
  · intro x hx
    simp only [Finset.mem_coe, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨x / 2, ?_, by change 2 * (x / 2) = x; omega⟩
    simp only [Finset.mem_coe, low, Finset.mem_Icc]
    omega

theorem reflect_double_maps {p : ℕ} (hp : p % 4 = 3) :
    Set.BijOn (fun x : ℕ => p - 2 * x) (high p : Set ℕ) (odds p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, high, odds, indices, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
    omega
  · intro x hx y hy he
    change p - 2 * x = p - 2 * y at he
    simp only [Finset.mem_coe, high, Finset.mem_Ioc] at hx hy
    omega
  · intro x hx
    simp only [Finset.mem_coe, odds, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨(p - x) / 2, ?_, by change p - 2 * ((p - x) / 2) = x; omega⟩
    simp only [Finset.mem_coe, high, Finset.mem_Ioc]
    omega

theorem sum_chi_evens {p : ℕ} [Fact p.Prime] :
    ∑ x ∈ evens p, chi p x = chi p 2 * ∑ x ∈ low p, chi p x := by
  rw [Finset.mul_sum]
  symm
  have hb := double_maps p
  apply Finset.sum_nbij (fun x => 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  simp [chi_field, Nat.cast_mul, map_mul]

theorem sum_chi_odds {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x ∈ odds p, chi p x = -(chi p 2 * ∑ x ∈ high p, chi p x) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  symm
  have hb := reflect_double_maps hp
  apply Finset.sum_nbij (fun x => p - 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  have hx' := Finset.mem_Ioc.mp hx
  simp only [chi_field, Nat.cast_sub (show 2 * x ≤ p by omega), Nat.cast_mul, ZMod.natCast_self, zero_sub]
  conv_rhs => rw [← neg_one_mul, map_mul, chi_neg_one hp, map_mul, neg_one_mul]

theorem sum_half_partition (p : ℕ) :
    (∑ x ∈ indices p, chi p x) = (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) := by
  have hsplit : low p ∪ high p = indices p := by
    ext x
    simp only [Finset.mem_union, low, high, indices, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (low p) (high p) := by
    rw [Finset.disjoint_left]
    simp only [low, high, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]

theorem excess_relation {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) =
      chi p 2 * (∑ x ∈ low p, chi p x) - chi p 2 * (∑ x ∈ high p, chi p x) := by
  rw [← sum_half_partition]
  have hh := Finset.sum_filter_add_sum_filter_not (s := indices p) (fun x : ℕ => x % 2 = 0) (chi p)
  change (∑ x ∈ evens p, chi p x) + (∑ x ∈ odds p, chi p x) = _ at hh
  rw [← hh, sum_chi_evens, sum_chi_odds hp, sub_eq_add_neg]

theorem nonresidue_count {p : ℕ} [Fact p.Prime] :
    2 * ((evenNonresidues p).card : ℤ) =
      (((p - 1) / 2 / 2 : ℕ) : ℤ) - chi p 2 * (∑ x ∈ low p, chi p x) := by
  have hsum : (∑ x ∈ evens p, chi p x) = ((evens p).card : ℤ) - 2 * ((evenNonresidues p).card : ℤ) := by
    have hsign (x : ℕ) (hx : x ∈ evens p) :
        chi p x = 1 - 2 * (if chi p x = -1 then 1 else 0) := by
      have hx' : x ∈ indices p := Finset.mem_of_mem_filter _ hx
      have hz := cast_ne_zero_of_mem hx'
      have hc := quadraticChar_dichotomy hz
      rw [← chi_field] at hc
      rcases hc with h | h <;> norm_num [h]
    rw [Finset.sum_congr rfl hsign, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he : (evens p).filter (fun x => chi p x = -1) = evenNonresidues p := by
      ext x
      simp [evens, evenNonresidues, and_assoc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, he]
    simp
  have hb := double_maps p
  have hcard := Finset.card_nbij _ hb.mapsTo hb.injOn hb.surjOn
  change (low p).card = (evens p).card at hcard
  rw [show (low p).card = (p - 1) / 2 / 2 by simp [low, Nat.card_Icc]] at hcard
  rw [sum_chi_evens, ← hcard] at hsum
  omega

theorem chi_two_cases {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (p % 8 = 3 → chi p 2 = -1) ∧ (p % 8 = 7 → chi p 2 = 1) := by
  have hp2 : p ≠ 2 := by omega
  rw [chi_field]
  have hcast : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (Fact.out : p.Prime).two_le
    omega
  change (_ → quadraticChar (ZMod p) (2 : ZMod p) = _) ∧ _
  constructor
  · intro h
    apply (quadraticChar_neg_one_iff_not_isSquare).mpr
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  · intro h
    apply (quadraticChar_one_iff_isSquare hcast).mpr
    exact (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h)

/-- Dirichlet's quadratic-excess class-number identity for p ≡ 7 mod 8,
with the class number expressed by the reduced-form enumeration in the statement. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 7 → (∑ x ∈ indices p, chi p x) = (h p : ℤ)

theorem main : H2 → type_of% @OMA.S_oeis_a319882.main := by
  intro h2 p hp h2p
  let : Fact p.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2p)
  constructor
  · intro hn
    by_cases h4 : p % 4 = 1
    · rw [FourthPowerSign.case_mod_four_eq_one hp h4]
      have : p % 8 = 1 ∨ p % 8 = 5 := by omega
      omega
    · have h4' : p % 4 = 3 := by omega
      have h3 : p % 8 = 3 := by omega
      have hc := (chi_two_cases h4').1 h3
      have he := excess_relation h4'
      rw [hc, neg_one_mul, neg_one_mul] at he
      have hlow : ∑ x ∈ low p, chi p x = 0 := by omega
      have hcount := nonresidue_count (p := p)
      rw [hlow, mul_zero, sub_zero] at hcount
      rw [raw_fourth_parity hp h4', unfolded_count h4']
      omega
  · intro h7
    have h4 : p % 4 = 3 := by omega
    have hc := (chi_two_cases h4).2 h7
    have he := excess_relation h4
    rw [hc, one_mul, one_mul] at he
    have hhigh : ∑ x ∈ high p, chi p x = 0 := by omega
    have hlow := h2 p hp h7
    rw [sum_half_partition, hhigh, add_zero] at hlow
    have hcount := nonresidue_count (p := p)
    rw [hc, one_mul, hlow] at hcount
    rw [raw_fourth_parity hp h4, unfolded_count h4]
    omega

end A319882Parity

end

section

/-!
# The Dirichlet quadratic excess for primes congruent to seven modulo eight

The binary quadratic form argument and the Abel limit for the Dirichlet
L-value are adapted from the merged A002143 proof by @PrimordialAA.
At 2 the prime now splits. Writing an odd residue as 2t+1 gives
the polynomial t²+t+(p+1)/4, whose two roots modulo 2 each lift uniquely
at every subsequent power. The signed quadratic Gauss sum comes from
the Landsberg–Schaar argument in the merged A329649 proof by @Jakeybakeypants.
Finally doubling and reflecting the half-interval express the weighted
sum of the character as minus p times its quadratic excess.
-/

namespace DyadicRoots
open Finset

def roots (c m : ℕ) := (range m).filter fun t => m ∣ t*t+t+c

private theorem doubling (c m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    (roots c (2*m)).card = (roots c m).card := by
  let F (t : ℕ) := t*t+t+c
  have inc (t : ℕ) : F (t+m) = F t + m*(2*t+m+1) := by dsimp [F]; ring
  have halves (t : ℕ) (ht : m ∣ F t) : 2*m ∣ F (t+m) ↔ ¬2*m ∣ F t := by
    obtain ⟨q,hq⟩ := ht
    rw [inc, hq, ← Nat.mul_add, mul_comm 2 m]
    simp only [Nat.mul_dvd_mul_iff_left hm]
    omega
  have remval (t : ℕ) (ht : t < 2*m) : t%m = if t < m then t else t-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ t),Nat.mod_eq_of_lt (by omega : t-m < m)]
  have small (t : ℕ) (ht : t∈roots c (2*m)) : t%m∈roots c m := by
    simp only [roots,mem_filter,mem_range] at ht ⊢
    refine ⟨Nat.mod_lt _ hm,?_⟩
    have ha : m ∣ F t := (dvd_mul_left m 2).trans ht.2
    change m ∣ F (t%m)
    have hr := remval t ht.1
    by_cases h : t < m
    · simpa [Nat.mod_eq_of_lt h] using ha
    · rw [if_neg h] at hr
      have hb : t = t%m+m := by omega
      have hz := inc (t%m)
      rw [←hb] at hz
      rw [hz] at ha
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ha
  apply Finset.card_bij (fun t _ => t%m) small
  · intro a ha b hb hab
    obtain ⟨ha_lt,had⟩ := (Finset.mem_filter.mp ha)
    obtain ⟨hb_lt,hbd⟩ := (Finset.mem_filter.mp hb)
    simp only [mem_range] at ha_lt hb_lt
    change 2*m ∣ F a at had
    change 2*m ∣ F b at hbd
    have h0 := (Finset.mem_filter.mp (small a ha)).2
    change m ∣ F (a%m) at h0
    have hma := remval a ha_lt
    have hmb := remval b hb_lt
    by_cases h1 : a < m <;> by_cases h2 : b < m <;> simp only [h1,h2,↓reduceIte] at hma hmb
    · omega
    · have hx : b=a+m := by omega
      have hy : a%m=a := Nat.mod_eq_of_lt h1
      rw [hy] at h0
      exact False.elim ((halves a h0).mp (hx ▸ hbd) had)
    · have hx : a=b+m := by omega
      have hy : a%m=b := by omega
      rw [hy] at h0
      exact False.elim ((halves b h0).mp (hx ▸ had) hbd)
    · omega
  · intro t ht
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp ht
    have ht_m := Finset.mem_range.mp hlt
    change m ∣ F t at hd
    by_cases h : 2*m ∣ F t
    · exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩,Nat.mod_eq_of_lt ht_m⟩
    · exact ⟨t+m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(halves t hd).mpr h⟩,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt ht_m]⟩

theorem card (c : ℕ) (hc : 2 ∣ c) {k : ℕ} (hk : 1 ≤ k) : (roots c (2^k)).card = 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs : roots c 2 = range 2 := by
      ext t
      simp only [roots,mem_filter,mem_range,and_iff_left_iff_imp]
      intro ht
      interval_cases t <;> omega
    simp [hs]
  | succ n hn ih =>
    rw [pow_succ',doubling _ _ (by positivity) (dvd_pow_self _ (by omega : n ≠ 0)),ih]

end DyadicRoots

namespace DyadicRoots

theorem quad_count {p k : ℕ} (h8 : p % 8 = 7) (hk : 1 ≤ k) :
    ((Finset.range (2 * 2^k)).filter (fun b => 4 * 2^k ∣ b^2+p)).card = 2 := by
  let c := (p+1)/4
  have hc : 4*c = p+1 := by dsimp [c]; omega
  have he : 2 ∣ c := by dsimp [c]; omega
  let m := 2^k
  change ((Finset.range (2*m)).filter _).card=2
  have ident (t : ℕ) : 4*(t*t+t+c)=(2*t+1)^2+p := by nlinarith [hc]
  refine Eq.trans ?_ (card c he hk)
  apply Eq.symm
  apply Finset.card_bij (fun t _ => 2*t+1)
  · intro t ht
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp ht
    have hh : t < m := Finset.mem_range.mp hlt
    change m ∣ t*t+t+c at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ident t ▸ Nat.mul_dvd_mul_left 4 hd⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp hb
    have hb_lt := Finset.mem_range.mp hlt
    change 4*m ∣ b^2+p at hd
    have even := (show 2 ∣ 4*m by exact ⟨2*m,by ring⟩).trans hd
    have bodd : b % 2 = 1 := by
      by_contra! h
      have ha : b = 2*(b/2) := by omega
      have hsq : b^2 = 2*(2*(b/2)^2) := calc
        b^2 = (2*(b/2))^2 := congrArg (fun x : ℕ => x^2) ha
        _ = _ := by ring
      rw [hsq] at even
      omega
    have hb' : 2*(b/2)+1=b := by omega
    have hf := ident (b/2)
    rw [hb'] at hf
    rw [← hf] at hd
    exact ⟨b/2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hd⟩,hb'⟩

end DyadicRoots

namespace QuadraticSign
open Finset Filter
open scoped BigOperators Topology

noncomputable def quadSum (p : ℕ) : ℂ :=
  ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ))

lemma cexp_two_pi_I_mul_div_mod (m : ℕ) (hm : 0 < m) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : (n : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n m).symm
  rw [hdiv]
  have hsplit : 2 * Real.pi * Complex.I * ((m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ)) / (m : ℂ) =
      ((n / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ) := by
    field_simp
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

lemma sum_roots_of_unity_zero {m : ℕ} (hm : 1 < m) :
    ∑ a ∈ range m, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = ζ ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζm : ζ ^ m = 1 := by
    rw [← hpow m]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : 2 * Real.pi * Complex.I * (m : ℂ) / (m : ℂ) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    have hre : ζ.re = 1 := by rw [h]; simp
    have harg : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcos : ζ.re = Real.cos (2 * Real.pi / (m : ℝ)) := by
      dsimp only [ζ]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hcos] at hre
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h0 : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]; nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hle⟩ h0
    rw [Real.cos_zero] at hlt
    linarith
  have hgeom : (ζ - 1) * ∑ a ∈ range m, ζ ^ a = 0 := by
    rw [mul_comm, geom_sum_mul, hζm, sub_self]
  have hsum : ∑ a ∈ range m, ζ ^ a = 0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
  simpa only [hpow] using hsum

lemma quadSum_eq_gaussSum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = ∑ a ∈ range p, (jacobiSym (a : ℤ) p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hcard_sq : ∀ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) =
        (1 : ℂ) + (jacobiSym (a : ℤ) p : ℂ) := by
    intro a ha
    have ha_lt : a < p := mem_range.mp ha
    by_cases ha0 : a = 0
    · subst ha0
      have hfilt : (range p).filter (fun r => r ^ 2 % p = 0) = {0} := by
        ext r; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hr, hmod⟩
          have hdvd : p ∣ r ^ 2 := Nat.dvd_of_mod_eq_zero hmod
          have : p ∣ r := hp.dvd_of_dvd_pow hdvd
          obtain ⟨k, rfl⟩ := this
          cases k with
          | zero => simp
          | succ k => nlinarith
        · rintro rfl; exact ⟨hp_pos, by simp⟩
      rw [hfilt, card_singleton, Nat.cast_zero, jacobiSym.zero_left hp.one_lt]
      simp
    · have ha_zmod : (a : ZMod p) ≠ 0 := by
        intro h
        have := (ZMod.natCast_eq_zero_iff a p).mp h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) this
        omega
      by_cases hsq : IsSquare (a : ZMod p)
      · have hleg : jacobiSym (a : ℤ) p = 1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff' p ha_zmod]; exact hsq
        rw [hleg]
        obtain ⟨x, hx⟩ := hsq
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx; exact ha_zmod hx
        have hx_ne_neg : x ≠ -x := by
          intro h
          have h2x : (2 : ZMod p) * x = 0 := by
            have : x + x = 0 := by rw [← sub_eq_zero]; simpa [sub_neg_eq_add] using congr_arg (fun y => y - (-x)) h
            simpa [two_mul] using this
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
            have := Nat.le_of_dvd (by decide) this
            omega
          exact (mul_eq_zero.mp h2x).elim h2ne hx0
        have hval_ne : x.val ≠ (-x).val := fun h => hx_ne_neg (ZMod.val_injective p h)
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = {x.val, (-x).val} := by
          ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hr, hmod⟩
            have hrz : (r : ZMod p) ^ 2 = (a : ZMod p) := by
              have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
              simpa [ZMod.natCast_mod] using h1
            have hprod : ((r : ZMod p) - x) * ((r : ZMod p) + x) = 0 := by
              rw [show ((r : ZMod p) - x) * ((r : ZMod p) + x) = (r : ZMod p) ^ 2 - x * x by ring,
                hrz, ← hx, sub_self]
            rcases mul_eq_zero.mp hprod with h1 | h2
            · left
              have : (r : ZMod p) = x := sub_eq_zero.mp h1
              rw [← this, ZMod.val_natCast_of_lt hr]
            · right
              have : (r : ZMod p) = -x := eq_neg_of_add_eq_zero_left h2
              rw [← this, ZMod.val_natCast_of_lt hr]
          · rintro (rfl | rfl)
            · refine ⟨x.val_lt, ?_⟩
              have h1 : ((x.val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
            · refine ⟨(-x).val_lt, ?_⟩
              have h1 : (((-x).val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, neg_sq, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
        rw [hfilt, card_pair hval_ne]; norm_num
      · have hleg : jacobiSym (a : ℤ) p = -1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']; exact hsq
        rw [hleg]
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = ∅ := by
          rw [filter_eq_empty_iff]
          intro r _ hmod
          apply hsq
          refine ⟨(r : ZMod p), ?_⟩
          have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
          rw [ZMod.natCast_mod] at h1
          simpa [sq] using h1.symm
        rw [hfilt, card_empty]; norm_num
  have hgroup : quadSum p = ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
    unfold quadSum
    have h1 : ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) =
        ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)) :=
      sum_congr rfl fun r _ => cexp_two_pi_I_mul_div_mod p hp_pos (r ^ 2)
    rw [h1]
    have hfib := sum_fiberwise_of_maps_to (s := range p) (t := range p)
      (g := fun r => r ^ 2 % p)
      (f := fun r => Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)))
      (fun r _ => mem_range.mpr (Nat.mod_lt _ hp_pos))
    rw [← hfib]
    refine sum_congr rfl fun a _ => ?_
    calc ∑ r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ))
        = ∑ _r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) :=
          sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hrewrite : ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) =
      (∑ a ∈ range p, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) +
      (∑ a ∈ range p, (jacobiSym (a : ℤ) p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [hcard_sq a ha]; ring
  rw [hrewrite, sum_roots_of_unity_zero hp.one_lt, zero_add]

lemma summable_real_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  let f : ℤ → ℝ := fun n => Real.exp (-c * (n : ℝ) ^ 2)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => f n) := by
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    dsimp only [f]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ ((n : ℤ) : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    have h1 := (summable_nat_add_iff 1).mpr hnat
    exact h1.congr fun n => by dsimp only [f]; congr 1; push_cast; ring
  exact Summable.of_nat_of_neg_add_one (f := f) hnat hneg

lemma tendsto_theta_unshifted :
    Tendsto (fun a : ℝ => ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0,
      1 ≤ ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ∧
      ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ≤
        1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha_pos
    let f : ℤ → ℝ := fun m => Real.exp (-Real.pi / a * (m : ℝ) ^ 2)
    have hsum : Summable f := by
      simpa [f, neg_div] using summable_real_exp_neg_sq hc
    have hnat : Summable (fun n : ℕ => f n) :=
      hsum.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
      hsum.comp_injective fun i j h => by omega
    have hsplit : ∑' m : ℤ, f m =
        1 + 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
      rw [tsum_of_nat_of_neg_add_one (f := f) hnat hneg, hnat.tsum_eq_zero_add]
      have h0 : f (0 : ℕ) = 1 := by simp [f]
      have heq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_congr fun n => by dsimp only [f]; congr 1; push_cast; ring
      rw [h0, heq]; ring
    change 1 ≤ ∑' m : ℤ, f m ∧ ∑' m : ℤ, f m ≤ _
    rw [hsplit]
    constructor
    · have hnn : 0 ≤ ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    · set r := Real.exp (-Real.pi / a)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
      have hgeom : Summable (fun n : ℕ => r * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left r
      have hle : ∑' n : ℕ, f (n + 1 : ℕ) ≤ ∑' n : ℕ, r * r ^ n := by
        refine ((summable_nat_add_iff 1).mpr hnat).tsum_le_tsum (fun n => ?_) hgeom
        dsimp only [f, r]
        rw [← pow_succ', ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnsq : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have : -Real.pi / a = -(Real.pi / a) := neg_div _ _
        rw [this]
        nlinarith
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at hle
      linarith
  have hlim_r : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun a : ℝ => Real.pi * a⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hinv
    have hneg : Tendsto (fun a : ℝ => -Real.pi / a) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp hmul).congr fun a => by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim_hi : Tendsto (fun a : ℝ => 1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))))
      (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun a : ℝ => 1 - Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlim_r
    have hdiv : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := hlim_r.div hsub one_ne_zero
      rw [zero_div] at h
      exact h
    simpa using tendsto_const_nhds.add (hdiv.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

lemma tendsto_sqrt_mul_theta_shift {p : ℕ} (hp : 0 < p) (r : ℕ) (hr : r < p) :
    Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmain : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have hcomp : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((p : ℝ) ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < t * (p : ℝ) ^ 2; positivity
    have htheta := tendsto_theta_unshifted.comp hcomp
    have hscaled : Tendsto (fun t : ℝ => (1 / (p : ℝ)) *
        ∑' m : ℤ, Real.exp (-Real.pi / (t * (p : ℝ) ^ 2) * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using htheta.const_mul (1 / (p : ℝ))
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have ha_pos : 0 < t * (p : ℝ) ^ 2 := by positivity
    have hpois := Real.tsum_exp_neg_mul_int_sq ha_pos
    have hrew : (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)) =
        ∑' q : ℤ, Real.exp (-Real.pi * (t * (p : ℝ) ^ 2) * (q : ℝ) ^ 2) :=
      tsum_congr fun q => by congr 1; ring
    rw [hrew, hpois]
    have hsqrt_eq : (t * (p : ℝ) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt t * (p : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ht_pos.le, Real.sqrt_sq hp_pos.le]
    rw [hsqrt_eq]
    have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
  have hsand : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2) ≤
        Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ∧
      Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ≤
        Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hpt_pos : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
    have hexp_le : ∀ x y : ℝ, y ≤ x → Real.exp (-Real.pi * t * x) ≤ Real.exp (-Real.pi * t * y) := by
      intro x y hxy
      apply Real.exp_le_exp.mpr
      have : -Real.pi * t * x = -(Real.pi * t) * x := by ring
      have : -Real.pi * t * y = -(Real.pi * t) * y := by ring
      nlinarith
    let f0 : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)
    let fr : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2)
    have hsum0 : Summable f0 := by
      have := summable_real_exp_neg_sq (show 0 < Real.pi * t * (p : ℝ) ^ 2 by positivity)
      exact this.congr fun q => by dsimp only [f0]; congr 1; ring
    have hnat0 : Summable (fun n : ℕ => f0 n) := hsum0.comp_injective Int.ofNat_injective
    have hneg0 : Summable (fun n : ℕ => f0 (-((n : ℤ) + 1))) :=
      hsum0.comp_injective fun i j h => by omega
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr_le : (r : ℝ) ≤ p := by exact_mod_cast hr.le
    have hnat_r : Summable (fun n : ℕ => fr n) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => hexp_le _ _ ?_)
      have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
      nlinarith
    have hneg_r : Summable (fun n : ℕ => fr (-((n : ℤ) + 1))) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      dsimp only [fr, f0]
      have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
        push_cast; ring
      rw [hval, neg_sq]
      refine hexp_le _ _ ?_
      have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
      push_cast; nlinarith
    have hle_nat : ∑' n : ℕ, fr n ≤ ∑' n : ℕ, f0 n :=
      hnat_r.tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
        nlinarith)) hnat0
    have hge_nat : ∑' n : ℕ, f0 (n + 1 : ℕ) ≤ ∑' n : ℕ, fr n :=
      ((summable_nat_add_iff 1).mpr hnat0).tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith)) hnat_r
    have hle_neg : ∑' n : ℕ, fr (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, f0 n :=
      hneg_r.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        rw [hval, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith) hnat0
    have hge_neg : ∑' n : ℕ, f0 (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, fr (-((n : ℤ) + 1)) :=
      hneg0.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        have hval0 : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((p : ℝ) * n + p) := by
          push_cast; ring
        rw [hval, hval0, neg_sq, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        nlinarith) hneg_r
    have hsplit_r := tsum_of_nat_of_neg_add_one (f := fr) hnat_r hneg_r
    have hsplit_0 := tsum_of_nat_of_neg_add_one (f := f0) hnat0 hneg0
    have hnat0_shift := hnat0.tsum_eq_zero_add
    have h0_eq : f0 (0 : ℕ) = 1 := by simp [f0]
    have hneg0_eq : (∑' n : ℕ, f0 (-((n : ℤ) + 1))) = ∑' n : ℕ, f0 (n + 1 : ℕ) :=
      tsum_congr fun n => by dsimp only [f0]; congr 1; push_cast; ring
    have hlo : (∑' q : ℤ, f0 q) - 2 ≤ ∑' q : ℤ, fr q := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hge_nat, hge_neg]
    have hhi : ∑' q : ℤ, fr q ≤ (∑' q : ℤ, f0 q) + 2 := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hneg0_eq, hle_nat, hle_neg]
    exact ⟨mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg t)⟩
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlo_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) -
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.sub (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  have hhi_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) +
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.add (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => h.2)

def intModEquiv (m : ℕ) (hm : 0 < m) : Fin m × ℤ ≃ ℤ where
  toFun := fun x => (m : ℤ) * x.2 + (x.1.val : ℤ)
  invFun := fun n => (⟨(n % (m : ℤ)).toNat, by
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hlt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    omega⟩, n / (m : ℤ))
  left_inv := fun ⟨r, q⟩ => by
    ext
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr hrlt]
      omega
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hr hrlt, zero_add]
  right_inv := fun n => by
    dsimp only
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hto : ((n % (m : ℤ)).toNat : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hnn
    rw [hto, add_comm, Int.emod_add_mul_ediv]

lemma tsum_int_split {m : ℕ} (hm : 0 < m) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ r ∈ range m, ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ)) := by
  let he := intModEquiv m hm
  rw [← he.tsum_eq]
  have hprod : Summable (fun x : Fin m × ℤ => f (he x)) := hf.comp_injective he.injective
  have hinner : ∀ r : Fin m, Summable (fun q : ℤ => f (he (r, q))) :=
    fun r => hprod.comp_injective (fun _ _ h => by simpa using h)
  rw [hprod.tsum_prod' hinner, tsum_fintype]
  change ∑ b : Fin m, ∑' q : ℤ, f ((m : ℤ) * q + (b.val : ℤ)) = _
  exact Fin.sum_univ_eq_sum_range (fun r => ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ))) m

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [abs_div, h2] at hsin
  linarith

lemma mul_exp_neg_half_le_two {x : ℝ} (_hx : 0 ≤ x) :
    x * Real.exp (-x / 2) ≤ 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hneg : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, mul_inv_le_iff₀ hpos]
  linarith

lemma cpow_neg_I_half {p : ℕ} (hp : 0 < p) :
    (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (1 - Complex.I) / (Real.sqrt p : ℂ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hs_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  set z : ℂ := (((-(2 / (p : ℝ)) : ℝ) : ℂ)) * Complex.I
  set w : ℂ := (1 - Complex.I) / (Real.sqrt p : ℂ)
  have hz_ne : z ≠ 0 := by
    dsimp only [z]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have : (-(2 / (p : ℝ)) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hz_im : z.im = -(2 / (p : ℝ)) := by dsimp only [z]; simp
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_lt : z.arg < Real.pi := by
    have hlt := Complex.arg_le_pi z
    rcases eq_or_lt_of_le hlt with heq | hlt'
    · exfalso
      have h1 := (Complex.arg_eq_pi_iff.mp heq).2
      have h2 : (0 : ℝ) < 2 / (p : ℝ) := by positivity
      linarith
    · exact hlt'
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im]
    simp [Complex.log_im]
    ring
  have hw_sq : w ^ 2 = z := by
    dsimp only [w, z]
    have hsq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
      exact_mod_cast Real.sq_sqrt hp_pos.le
    rw [div_pow, hsq]
    have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; simp [Complex.I_sq]; ring
    rw [h1]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    push_cast
    field_simp
  have hz_cpow_sq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have hprod : (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = 0 := by
    rw [show (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = (z ^ (1 / 2 : ℂ)) ^ 2 - w ^ 2 by ring,
      hz_cpow_sq, hw_sq, sub_self]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hneg : z ^ (1 / 2 : ℂ) = -w := eq_neg_of_add_eq_zero_left h2
    have hre_neg : (z ^ (1 / 2 : ℂ)).re < 0 := by
      rw [hneg]
      have : (-w).re = -(1 / Real.sqrt p) := by
        dsimp only [w]
        rw [Complex.neg_re, Complex.div_ofReal_re]
        simp
      rw [this]
      linarith [div_pos one_pos hs_pos]
    have hre_pos : 0 < (z ^ (1 / 2 : ℂ)).re := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]
      have hlog : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
        rw [Complex.mul_re]
        simp [Complex.log_re]
        ring
      rw [Complex.exp_re, hlog, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    linarith

lemma landsberg_lim_LHS {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi * ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  have hterm : ∀ r ∈ range p,
      Tendsto (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) * ((1 / (p : ℝ) : ℝ) : ℂ))) := by
    intro r hr
    have hreal := tendsto_sqrt_mul_theta_shift hp_pos r (mem_range.mp hr)
    exact ((Complex.continuous_ofReal.tendsto (1 / (p : ℝ))).comp hreal).const_mul _
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
        ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
    have h := tendsto_finsetSum (range p) hterm
    convert h using 2
    unfold quadSum; rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hsumm : Summable (fun n : ℤ => Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    have hbase := summable_real_exp_neg_sq (show 0 < Real.pi * t by positivity)
    refine hbase.congr fun n => ?_
    rw [Complex.norm_exp]
    congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [a]; rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  rw [tsum_int_split hp_pos hsumm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hsplit_q : ∀ q : ℤ,
      Complex.exp (-Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2) =
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hexp_eq : -Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 =
        ((p * q ^ 2 + 2 * q * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ) +
          ((-Real.pi * t * ((p : ℝ) * q + r) ^ 2 : ℝ) : ℂ) := by
      dsimp only [a]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      push_cast
      field_simp
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.ofReal_exp]
  simp_rw [hsplit_q, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  ring

lemma landsberg_inv_a {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht : 0 < t) :
    (1 : ℂ) / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I +
        ((-((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have ha_ne : ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    linarith
  rw [div_eq_iff ha_ne]
  have hp0 : (p : ℝ) ≠ 0 := hp_rpos.ne'
  have hden0 : t ^ 2 + 4 / (p : ℝ) ^ 2 ≠ 0 := hden_pos.ne'
  apply Complex.ext
  · simp only [Complex.one_re, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im, Complex.sub_im]
    field_simp; ring
  · simp only [Complex.one_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.add_re, Complex.sub_re]
    field_simp; ring

lemma landsberg_u_props {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (t / (t ^ 2 + 4 / (p : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hden : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        have h1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h1.add tendsto_const_nhds
      have hnum : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hd0 : (4 / (p : ℝ) ^ 2) ≠ 0 := by positivity
      have hdiv := hnum.div hden hd0
      rw [zero_div] at hdiv
      exact hdiv
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      show 0 < u t
      dsimp only [u]; positivity
  have hsqrt_ratio : Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (u t)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
    have hcont : Tendsto (fun t : ℝ => Real.sqrt (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
      have h1 : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have h2 := (Real.continuous_sqrt.tendsto (4 / (p : ℝ) ^ 2)).comp h1
      have hsq : Real.sqrt (4 / (p : ℝ) ^ 2) = 2 / (p : ℝ) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hp_rpos.le,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rwa [hsq] at h2
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
    dsimp only [u]
    rw [Real.sqrt_div ht_pos.le, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht_pos).ne']
  exact ⟨hu_tend, hsqrt_ratio⟩

lemma landsberg_lim_Main {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi *
          (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hlim_u : Tendsto (fun t : ℝ =>
      ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) +
      (-Complex.I) ^ p *
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ))) := by
    have h0 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 0 (by decide)).comp hu_tend
    have h1 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 1 (by decide)).comp hu_tend
    have h0c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h0
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_zero, add_zero] using this
    have h1c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h1
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_one] using this
    exact h0c.add (h1c.const_mul _)
  have hrat_c : Tendsto (fun t : ℝ => ((Real.sqrt t / Real.sqrt (u t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((2 / (p : ℝ) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto (2 / (p : ℝ))).comp hsqrt_ratio
  have hprod := hrat_c.mul hlim_u
  have htarget : ((2 / (p : ℝ) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ)) =
      ((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p) := by push_cast; ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hsumm : Summable (fun n : ℤ =>
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
    rw [Complex.norm_exp]; congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  rw [tsum_int_split (m := 2) (by decide) hsumm, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  have heven : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) := by
    intro q
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * q ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          ((-Real.pi * u t * ((2 : ℝ) * q) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.ofReal_exp]
  have hodd : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2) =
      (-Complex.I) ^ p * ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hnegI : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) = (-Complex.I) ^ p := by
      rw [show -(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ) = (p : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul]
      congr 1
      rw [show -(Real.pi / 2 : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * (q ^ 2 + q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) +
          ((-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      hnegI, Complex.ofReal_exp]
  simp_rw [heven, hodd, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hsu_ne : (Real.sqrt (u t) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
  push_cast
  field_simp

lemma landsberg_err_pointwise {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht_pos : 0 < t) (n : ℤ) :
    ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi *
        (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
    (p : ℝ) * t * Real.exp (-Real.pi * (t / (t ^ 2 + 4 / (p : ℝ) ^ 2) / 2) * (n : ℝ) ^ 2) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  set a : ℂ := (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  set u : ℝ := t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  set δ : ℝ := -((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hfactor : Complex.exp (-Real.pi / a * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) =
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) *
        (Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    have h1 := landsberg_inv_a hp_pos ht_pos
    rw [show -Real.pi / a = -Real.pi * ((1 : ℂ) / a) by ring]
    dsimp only [a, u, δ] at h1 ⊢
    rw [h1]
    push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_exp]
  have hre_eq : (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2).re =
      -Real.pi * u * (n : ℝ) ^ 2 := by
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  rw [hre_eq]
  have hsin := norm_cexp_I_mul_sub_one_le (-Real.pi * δ * (n : ℝ) ^ 2)
  have habs : |-Real.pi * δ * (n : ℝ) ^ 2| = Real.pi * |δ| * (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hratio : |δ| = ((p : ℝ) / 2) * t * u := by
    dsimp only [δ, u]
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2), abs_of_nonneg (sq_nonneg t)]
    ring
  have hhalf := mul_exp_neg_half_le_two (show 0 ≤ Real.pi * u * (n : ℝ) ^ 2 by positivity)
  have hsplit_e : Real.exp (-Real.pi * u * (n : ℝ) ^ 2) =
      Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2) * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-Real.pi * u * (n : ℝ) ^ 2) *
          ‖Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1‖
      ≤ Real.exp (-Real.pi * u * (n : ℝ) ^ 2) * (Real.pi * |δ| * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (habs ▸ hsin) (Real.exp_pos _).le
    _ = ((p : ℝ) / 2 * t) *
          (Real.pi * u * (n : ℝ) ^ 2 * Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2)) *
          Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        rw [hratio, hsplit_e]; ring
    _ ≤ ((p : ℝ) / 2 * t) * 2 * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf (by positivity)) (Real.exp_pos _).le
    _ = (p : ℝ) * t * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by ring

lemma landsberg_lim_Err {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi *
            (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hbd_lim : Tendsto (fun t : ℝ =>
      (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hu2 : Tendsto (fun t : ℝ => u t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_iff.mp hu_tend).1.div_const 2
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < u t / 2
        dsimp only [u]; positivity
    have hth1 : Tendsto (fun t : ℝ => Real.sqrt (u t / 2) *
        ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have h := (tendsto_sqrt_mul_theta_shift (p := 1) (by decide) 0 (by decide)).comp hu2
      simpa only [Function.comp_def, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, div_one] using h
    have ht0 : Tendsto (fun t : ℝ => (p : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul (p : ℝ)
    have h1 := ((ht0.mul hsqrt_ratio).mul_const (Real.sqrt 2)).mul hth1
    simpa using h1
  refine squeeze_zero_norm' ?_ hbd_lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hpt : ∀ n : ℤ,
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
      (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    fun n => landsberg_err_pointwise hp_pos ht_pos n
  have hsumm_dom : Summable (fun n : ℤ => (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
    ((summable_real_exp_neg_sq (show 0 < Real.pi * (u t / 2) by positivity)).congr
      fun n => by congr 1; ring).mul_left _
  have hsumm_err : Summable (fun n : ℤ =>
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖) :=
    hsumm_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have htri : ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖ ≤
      ∑' n : ℤ, (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    (norm_tsum_le_tsum_norm hsumm_err).trans (hsumm_err.tsum_le_tsum hpt hsumm_dom)
  rw [tsum_mul_left] at htri
  calc Real.sqrt t * ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖
      ≤ Real.sqrt t * ((p : ℝ) * t * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg t)
    _ = (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) := by
        rw [Real.sqrt_div hu_pos.le]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsu : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp

lemma landsberg_schaar_prime {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  let LHS : ℝ → ℂ := fun t => (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  let MainSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  let ErrSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, (Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
  have hlim_LHS : Tendsto LHS (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) :=
    landsberg_lim_LHS hp_pos
  have hlim_Main : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t) (𝓝[>] 0)
      (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) :=
    landsberg_lim_Main hp_pos
  have hlim_Err : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * ErrSum t) (𝓝[>] 0) (𝓝 0) :=
    landsberg_lim_Err hp_pos
  have hlim_a : Tendsto a (𝓝[>] 0) (𝓝 (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsub := ht0.sub (tendsto_const_nhds (x := ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I))
    simpa [a] using hsub
  have hslit : (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    right; simp; exact hp_pos.ne'
  have hlim_inv_sqrt : Tendsto (fun t : ℝ => (1 : ℂ) / (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt p : ℂ) * (1 + Complex.I) / 2)) := by
    have hc : Tendsto (fun t : ℝ => (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))) :=
      hlim_a.cpow tendsto_const_nhds hslit
    rw [cpow_neg_I_half hp_pos] at hc
    have hw_ne : (1 - Complex.I) / (Real.sqrt p : ℂ) ≠ 0 := by
      refine div_ne_zero ?_ (by exact_mod_cast (Real.sqrt_pos.mpr hp_rpos).ne')
      intro h0; have := congr_arg Complex.re h0; simp at this
    have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hc hw_ne
    have hsimp : (1 : ℂ) / ((1 - Complex.I) / (Real.sqrt p : ℂ)) =
        (Real.sqrt p : ℂ) * (1 + Complex.I) / 2 := by
      have h1 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
      have hne : (1 - Complex.I : ℂ) ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this
      field_simp
      rw [← h1]; ring
    rwa [hsimp] at hdiv
  have hlim_RHS : Tendsto LHS (𝓝[>] 0)
      (𝓝 (((Real.sqrt p : ℂ) * (1 + Complex.I) / 2) *
        (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p)))) := by
    have hsum_me : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t + (Real.sqrt t : ℂ) * ErrSum t)
        (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
      simpa using hlim_Main.add hlim_Err
    have hprod := hlim_inv_sqrt.mul hsum_me
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hu_pos : 0 < u t := by dsimp only [u]; positivity
    have hare : 0 < (a t).re := by dsimp only [a]; simp [ht_pos]
    have hpois := Complex.tsum_exp_neg_mul_int_sq hare
    have hsumm1 : Summable (fun n : ℤ => Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [show -Real.pi / a t = -Real.pi * ((1 : ℂ) / a t) by ring]
      dsimp only [a, u]
      rw [landsberg_inv_a hp_pos ht_pos, hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hsumm2 : Summable (fun n : ℤ =>
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hdecomp : (∑' n : ℤ, Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) = MainSum t + ErrSum t := by
      dsimp only [MainSum, ErrSum]
      rw [← hsumm2.tsum_add (hsumm1.sub hsumm2)]
      exact tsum_congr fun n => by ring
    dsimp only [LHS]
    rw [hpois, hdecomp]
    ring
  have heq := tendsto_nhds_unique hlim_LHS hlim_RHS
  have hp_inv_ne : ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (1 / (p : ℝ)) ≠ 0 := by positivity
    exact_mod_cast this
  have hcancel : quadSum p = (Real.sqrt p : ℂ) * (1 + Complex.I) * (1 + (-Complex.I) ^ p) / 2 := by
    apply mul_left_cancel₀ hp_inv_ne
    rw [heq]; ring
  rw [hcancel]
  have hp4_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4_cases with h1 | h3
  · rw [if_pos h1]
    have hpow : (-Complex.I) ^ p = -Complex.I := by
      have : p = 4 * (p / 4) + 1 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + -Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
    rw [mul_assoc, this]; ring
  · rw [if_neg (by omega : p % 4 ≠ 1)]
    have hpow : (-Complex.I) ^ p = Complex.I := by
      have : p = 4 * (p / 4) + 3 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      ring_nf; simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
    rw [mul_assoc, this]; ring


end QuadraticSign

namespace ClassSeven

open Real Complex Filter Finset
open scoped Topology

/-! ### Part 1: Legendre symbol helpers and trigonometric identity -/

lemma legendreSym_congr (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

lemma abs_legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    |(legendreSym p a : ℝ)| ≤ 1 := by
  by_cases h : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr h]; simp
  · rcases legendreSym.eq_one_or_neg_one p h with h1 | h1 <;> rw [h1] <;> norm_num

lemma legendre_neg_one_of_mod8 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : p % 4 = 3 := by omega
  have hodd : p % 2 = 1 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  simp [h4, hodd]

lemma legendre_two_of_mod8 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    legendreSym p 2 = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [h8, hodd]

lemma legendre_sub_self (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) {r : ℕ} (hr : r ≤ p) :
    legendreSym p ((p - r : ℕ) : ℤ) = -legendreSym p (r : ℤ) := by
  have h1 : (((p - r : ℕ) : ℤ) : ZMod p) = -((r : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Nat.cast_sub hr, ZMod.natCast_self, zero_sub, Int.cast_natCast]
  have h2 : legendreSym p ((p - r : ℕ) : ℤ) = legendreSym p (-(r : ℤ)) :=
    legendreSym_congr p (by simpa using h1)
  rw [h2, show -(r : ℤ) = (-1) * (r : ℤ) by ring, legendreSym.mul, legendre_neg_one_of_mod8 p h8]
  ring

lemma sum_legendre_Icc_eq_zero (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) = 0 := by
  have hrev : ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) =
      ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Icc] at hr
      rw [Nat.sub_sub_self (by omega)]
  have hneg : ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) =
      -∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [legendre_sub_self p h8 (by omega)]
    push_cast
    ring
  linarith

noncomputable def sineGauss (p : ℕ) [Fact p.Prime] : ℝ :=
  ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) * Real.sin (2 * π * (r : ℝ) / p)

/-- Complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma eC_nat_mul (n : ℕ) (x : ℝ) : eC (n * x) = eC x ^ n := by
  simp only [eC, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

lemma eC_eq_cos_add_sin_mul_I (x : ℝ) :
    eC x = (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * Complex.I := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma eC_im (x : ℝ) : (eC x).im = Real.sin (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

lemma eC_re (x : ℝ) : (eC x).re = Real.cos (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * π * x)

lemma sineGauss_shift (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (a : ℤ) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) * Real.sin (2 * π * (a * r : ℤ) / p) =
      (legendreSym p a : ℝ) * sineGauss p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  by_cases ha : (p : ℤ) ∣ a
  · obtain ⟨k, rfl⟩ := ha
    have hleg : legendreSym p ((p : ℤ) * k) = 0 := by
      rw [legendreSym.eq_zero_iff]; simp
    rw [hleg, Int.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : 2 * π * (((p : ℤ) * k * r : ℤ) : ℝ) / p = ((k * r : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp [hp0]
    rw [harg]
    have : Real.sin (((k * r : ℤ) : ℝ) * (2 * π)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 (k * r)
    rw [this, mul_zero]
  · set a0 : ℕ := (a % (p : ℤ)).toNat
    have ha_mod_pos : 0 < a % (p : ℤ) := by
      have hnn := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hne : a % (p : ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
      omega
    have ha0_pos : 1 ≤ a0 := by omega
    have ha0_lt : a0 < p := by
      have := Int.emod_lt_of_pos a (Int.natCast_pos.mpr hp_pos); omega
    have ha0_cast : (a0 : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (by omega)
    have hleg_a : legendreSym p a = legendreSym p (a0 : ℤ) := by
      rw [ha0_cast, legendreSym.mod]
    have ha0_ne0 : (a0 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff a0 p).mp h
      have := Nat.le_of_dvd (by omega) hd; omega
    have ha0_ne0' : ((a0 : ℤ) : ZMod p) ≠ 0 := by simpa using ha0_ne0
    have hleg_sq : (legendreSym p (a0 : ℤ) : ℝ) ^ 2 = 1 := by
      rcases legendreSym.eq_one_or_neg_one p ha0_ne0' with h | h <;> rw [h] <;> norm_num
    rw [hleg_a, sineGauss, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => (a0 * r) % p) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      have hndvd : ¬ p ∣ a0 * r := fun h => by
        rcases hp.dvd_mul.mp h with h1 | h2
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (by omega) h2; omega
      have hpos : 0 < (a0 * r) % p := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      have hlt := Nat.mod_lt (a0 * r) hp_pos; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Icc] at hr₁ hr₂
      have hz : (a0 : ZMod p) * (r₁ : ZMod p) = (a0 : ZMod p) * (r₂ : ZMod p) := by
        have h' : (((a0 * r₁) % p : ℕ) : ZMod p) = (((a0 * r₂) % p : ℕ) : ZMod p) := congrArg Nat.cast heq
        simpa [ZMod.natCast_mod] using h'
      have hr_eq := mul_left_cancel₀ ha0_ne0 hz
      have hmod : r₁ % p = r₂ % p := by rw [← ZMod.val_natCast, ← ZMod.val_natCast, hr_eq]
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      set v : ZMod p := (a0 : ZMod p)⁻¹ * (u : ZMod p)
      have hv0 : v ≠ 0 := by
        apply mul_ne_zero (inv_ne_zero ha0_ne0)
        intro h
        have hd := (ZMod.natCast_eq_zero_iff u p).mp h
        have := Nat.le_of_dvd (by omega) hd; omega
      have hv_pos : 1 ≤ v.val := Nat.pos_of_ne_zero (fun h => hv0 ((ZMod.val_eq_zero v).mp h))
      refine ⟨v.val, Finset.mem_Icc.mpr ⟨hv_pos, by have := v.val_lt; omega⟩, ?_⟩
      have h1 : (((a0 * v.val) : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        simp [v, mul_inv_cancel_left₀ ha0_ne0]
      have h2 : (((a0 * v.val) : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast] at h2
      exact h2.trans (Nat.mod_eq_of_lt (by omega))
    · intro r _
      have hsin : Real.sin (2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p) =
          Real.sin (2 * π * ((a0 * r % p : ℕ) : ℝ) / p) := by
        have hcong : (p : ℤ) ∣ (a * (r : ℤ) - ((a0 * r % p : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have ha_zm : (a : ZMod p) = (a0 : ZMod p) := by
            have := congrArg (Int.cast (R := ZMod p)) ha0_cast
            simpa [ZMod.intCast_mod] using this.symm
          push_cast
          rw [ha_zm, sub_self]
        obtain ⟨k, hk⟩ := hcong
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        set m0 : ℕ := a0 * r % p
        have hkr : ((a * (r : ℤ) : ℤ) : ℝ) = (m0 : ℝ) + (p : ℝ) * (k : ℝ) := by
          have hz : a * (r : ℤ) = (m0 : ℤ) + (p : ℤ) * k := by linarith
          have hr' := congrArg (Int.cast (R := ℝ)) hz
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hr'
        have harg : 2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p =
            2 * π * (m0 : ℝ) / p + k * (2 * π) := by
          rw [hkr]; field_simp [hp0]
        rw [harg, Real.sin_add_int_mul_two_pi]
      have hleg_r : (legendreSym p (r : ℤ) : ℝ) =
          (legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p ((a0 * r % p : ℕ) : ℤ) : ℝ) := by
        have h1 : legendreSym p ((a0 * r % p : ℕ) : ℤ) =
            legendreSym p (a0 : ℤ) * legendreSym p (r : ℤ) := by
          rw [← legendreSym.mul]
          exact legendreSym_congr p (by simp)
        rw [h1]; push_cast
        calc
          (legendreSym p (r : ℤ) : ℝ)
              = (legendreSym p (a0 : ℤ) : ℝ) ^ 2 * (legendreSym p (r : ℤ) : ℝ) := by
                  rw [hleg_sq, one_mul]
          _ = (legendreSym p (a0 : ℤ) : ℝ) * ((legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p (r : ℤ) : ℝ)) := by
                  ring
      rw [hsin, hleg_r, mul_assoc]

noncomputable def LPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ) / n

/-- Partial sum of `χ_p` up to `N`. -/
noncomputable def chiSum (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ)

lemma sum_legendre_block_eq_zero (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (m : ℕ) :
    ∑ k ∈ Finset.range p, (legendreSym p ((m + k : ℕ) : ℤ) : ℝ) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have h0 : ∑ k ∈ Finset.range p, (legendreSym p (k : ℤ) : ℝ) = 0 := by
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [sum_legendre_Icc_eq_zero p h8]
  rw [← h0]
  refine Finset.sum_bij (fun k _ => (m + k) % p) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_range] at hk₁ hk₂
    have hz : ((m + k₁ : ℕ) : ZMod p) = ((m + k₂ : ℕ) : ZMod p) := by
      have h' : (((m + k₁) % p : ℕ) : ZMod p) = (((m + k₂) % p : ℕ) : ZMod p) := congrArg Nat.cast heq
      simpa [ZMod.natCast_mod] using h'
    push_cast at hz
    have hkeq : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel hz
    have hmod : k₁ % p = k₂ % p := by rw [← ZMod.val_natCast, ← ZMod.val_natCast, hkeq]
    rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
  · intro u hu
    simp only [Finset.mem_range] at hu
    set v : ZMod p := (u : ZMod p) - (m : ZMod p)
    refine ⟨v.val, Finset.mem_range.mpr v.val_lt, ?_⟩
    have h1 : ((m + v.val : ℕ) : ZMod p) = (u : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp [v]
    have h2 : ((m + v.val : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu] at h2
    exact h2
  · intro k _
    congr 1
    exact legendreSym_congr p (by simp)

lemma abs_chiSum_le (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (N : ℕ) :
    |chiSum p N| ≤ p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hlt : N < p
    · calc
        |chiSum p N| ≤ ∑ n ∈ Finset.Icc 1 N, |(legendreSym p n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_legendreSym_le_one p (n : ℤ)
        _ = (N : ℝ) := by simp
        _ ≤ (p : ℝ) := by exact_mod_cast hlt.le
    · have hge : p ≤ N := Nat.le_of_not_lt hlt
      have hsplit : chiSum p N = chiSum p (N - p) +
          ∑ k ∈ Finset.range p, (legendreSym p (((N - p + 1) + k : ℕ) : ℤ) : ℝ) := by
        simp only [chiSum]
        have hIcc : Finset.Icc 1 N = Finset.Icc 1 (N - p) ∪ Finset.Icc (N - p + 1) N := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (N - p)) (Finset.Icc (N - p + 1) N) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hIcc, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun x _ => x - (N - p + 1)) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨N - p + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; simp only [Finset.mem_Icc] at hx
          rw [show N - p + 1 + (x - (N - p + 1)) = x by omega]
      rw [hsplit, sum_legendre_block_eq_zero p h8, add_zero]
      exact ih (N - p) (by omega)

/-- Summation by parts on `Icc (M + 1) N` against a nonincreasing nonnegative function `f`. -/
lemma abel_sum_Icc_bound (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7)
    {M N : ℕ} (hMN : M ≤ N) {f : ℕ → ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_anti : ∀ n, M + 1 ≤ n → f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  by_cases hEq : M = N
  · subst hEq
    have : Finset.Icc (M + 1) M = ∅ := by ext x; simp
    rw [this, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0) (hf_nonneg _)
  have hlt : M < N := Nat.lt_of_le_of_ne hMN hEq
  have hdiff : ∀ n : ℕ, 1 ≤ n → (legendreSym p n : ℝ) = chiSum p n - chiSum p (n - 1) := by
    intro n hn
    simp only [chiSum]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have habel : ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n =
      chiSum p N * f N - chiSum p M * f (M + 1) +
        ∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ N by omega)
    clear hMN hEq hlt
    induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
      have hEmp : Finset.Icc (M + 1) M = ∅ := by ext x; simp
      rw [hEmp, Finset.sum_empty, add_zero, hdiff (M + 1) (by omega), Nat.add_sub_cancel]
      ring
    | succ k ih =>
      have hIcc1 : Finset.Icc (M + 1) (M + 1 + (k + 1)) =
          insert (M + 1 + (k + 1)) (Finset.Icc (M + 1) (M + 1 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (Finset.Icc (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        hdiff (M + 1 + (k + 1)) (by omega)]
      have hsub : M + 1 + (k + 1) - 1 = M + 1 + k := by omega
      rw [hsub, show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  rw [habel]
  have htele : ∑ n ∈ Finset.Icc (M + 1) (N - 1), (f n - f (n + 1)) = f (M + 1) - f N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ N by omega)
    clear hMN hEq hlt habel hf_anti
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc2 : Finset.Icc (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (Finset.Icc (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  have hsum_bound : |∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))| ≤
      (p : ℝ) * (f (M + 1) - f N) := by
    calc
      |∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))|
          ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), |chiSum p n * (f n - f (n + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), (p : ℝ) * (f n - f (n + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_Icc] at hn
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf_anti n hn.1))]
            exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 n) (sub_nonneg.mpr (hf_anti n hn.1))
      _ = (p : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (N - 1), (f n - f (n + 1)) := by rw [← Finset.mul_sum]
      _ = (p : ℝ) * (f (M + 1) - f N) := by rw [htele]
  have h1 : |chiSum p N * f N| ≤ (p : ℝ) * f N := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg N)]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 N) (hf_nonneg N)
  have h2 : |chiSum p M * f (M + 1)| ≤ (p : ℝ) * f (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg (M + 1))]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 M) (hf_nonneg (M + 1))
  have htri1 := abs_add_le (chiSum p N * f N - chiSum p M * f (M + 1))
    (∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)))
  have htri2 := abs_sub (chiSum p N * f N) (chiSum p M * f (M + 1))
  linarith

lemma cauchySeq_LPartial (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    CauchySeq (LPartial p) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (p : ℝ) / ε)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  wlog hle : m ≤ n generalizing m n
  · rw [Real.dist_eq, abs_sub_comm]
    exact this n hn m hm (le_of_not_ge hle)
  rw [Real.dist_eq, abs_sub_comm]
  have hsub : LPartial p n - LPartial p m =
      ∑ k ∈ Finset.Icc (m + 1) n, (legendreSym p k : ℝ) * ((k : ℝ)⁻¹) := by
    simp only [LPartial, div_eq_mul_inv]
    have hIcc : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]; ring
  rw [hsub]
  have hb := abel_sum_Icc_bound p h8 hle (f := fun k : ℕ => (k : ℝ)⁻¹)
    (fun k => inv_nonneg.mpr (Nat.cast_nonneg k))
    (fun k hk => inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k))
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hgt : 2 * (p : ℝ) / ε < ((m + 1 : ℕ) : ℝ) := by
    have : (N₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show N₀ < m + 1 by omega)
    linarith
  have hlt : 2 * (p : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    exact (div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _)
  exact lt_of_le_of_lt hb hlt

/-- The limit value `L(1, χ_p) = lim_{N → ∞} ∑_{n=1}^N (n/p)/n`. -/
noncomputable def LVal (p : ℕ) [Fact p.Prime] : ℝ :=
  limUnder atTop (LPartial p)

lemma tendsto_LPartial (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    Tendsto (LPartial p) atTop (𝓝 (LVal p)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h8)).choose_spec |> fun h => by
    have heq : LVal p = (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h8)).choose :=
      tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, h⟩) h
    rwa [heq]

/-- Abel power series `F_p(t) = ∑' n, (n/p)/n * t^n` for `0 < t < 1`. -/
noncomputable def abelF (p : ℕ) [Fact p.Prime] (t : ℝ) : ℝ :=
  ∑' n : ℕ, (legendreSym p n : ℝ) / n * t ^ n

lemma summable_abelF (p : ℕ) [Fact p.Prime] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ => (legendreSym p n : ℝ) / n * t ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
    (summable_geometric_of_lt_one ht0 ht1) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0 n)]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hchi := abs_legendreSym_le_one p (n : ℤ)
    have hdiv : |(legendreSym p n : ℝ)| / |(n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_le_one (by linarith)]
      linarith
    nlinarith [pow_nonneg ht0 n]

private lemma summable_LPartial_mul_pow (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : Summable (fun n : ℕ => LPartial p n * t ^ n) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, |LPartial p n| ≤ B := by
    obtain ⟨C, hC⟩ := (tendsto_LPartial p h8).bddAbove_range
    obtain ⟨D, hD⟩ := (tendsto_LPartial p h8).bddBelow_range
    refine ⟨max |C| |D| + 1, fun n => ?_⟩
    have h1 : LPartial p n ≤ C := hC ⟨n, rfl⟩
    have h2 : D ≤ LPartial p n := hD ⟨n, rfl⟩
    rw [abs_le]
    constructor <;> linarith [le_abs_self C, neg_abs_le D, le_max_left |C| |D|, le_max_right |C| |D|]
  refine Summable.of_norm_bounded (g := fun n : ℕ => B * t ^ n)
    ((summable_geometric_of_lt_one ht0 ht1).mul_left B) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
  exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg ht0 n)

lemma abelF_eq_one_sub_mul_tsum (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    abelF p t = (1 - t) * ∑' n : ℕ, LPartial p n * t ^ n := by
  have hsumL := summable_LPartial_mul_pow p h8 ht0 ht1
  have hsumL_shift : Summable (fun n : ℕ => LPartial p n * t ^ (n + 1)) := by
    simpa [pow_succ, mul_assoc] using hsumL.mul_right t
  have hL0 : LPartial p 0 = 0 := by simp [LPartial]
  have hstep : ∀ n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) =
      LPartial p (n + 1) * t ^ (n + 1) - LPartial p n * t ^ (n + 1) := by
    intro n
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [LPartial]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have h1 : abelF p t = ∑' n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) := by
    rw [abelF, (summable_abelF p ht0 ht1).tsum_eq_zero_add]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
  have h2 : (∑' n : ℕ, LPartial p (n + 1) * t ^ (n + 1)) = ∑' n : ℕ, LPartial p n * t ^ n := by
    rw [hsumL.tsum_eq_zero_add, hL0, zero_mul, zero_add]
  have h3 : (∑' n : ℕ, LPartial p n * t ^ (n + 1)) = t * ∑' n : ℕ, LPartial p n * t ^ n := by
    simp_rw [pow_succ', ← mul_assoc, mul_comm _ t, mul_assoc]
    rw [tsum_mul_left]
  rw [h1]
  simp_rw [hstep]
  have hsum_succ : Summable (fun n : ℕ => LPartial p (n + 1) * t ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsumL
  rw [hsum_succ.tsum_sub hsumL_shift, h2, h3]
  ring

lemma tendsto_abelF (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    Tendsto (abelF p) (𝓝[<] 1) (𝓝 (LVal p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_LPartial p h8) (ε / 2) (by linarith)
  set C : ℝ := ∑ n ∈ Finset.range N₀, |LPartial p n - LVal p|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set δ : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with t ⟨htlo, ht1⟩
  have ht0 : 0 ≤ t := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have h1t : 0 < 1 - t := by linarith
  rw [Real.dist_eq, abelF_eq_one_sub_mul_tsum p h8 ht0 ht1]
  have hgeom : (1 - t) * ∑' n : ℕ, t ^ n = 1 := by
    rw [tsum_geometric_of_lt_one ht0 ht1]; field_simp [h1t.ne']
  have hL := summable_LPartial_mul_pow p h8 ht0 ht1
  have hV : Summable (fun n : ℕ => LVal p * t ^ n) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left (LVal p)
  have hsum_diff : Summable (fun n : ℕ => (LPartial p n - LVal p) * t ^ n) := by
    simpa [sub_mul] using hL.sub hV
  have hrew : (1 - t) * (∑' n : ℕ, LPartial p n * t ^ n) - LVal p =
      (1 - t) * ∑' n : ℕ, (LPartial p n - LVal p) * t ^ n := by
    have hsub : (∑' n : ℕ, (LPartial p n - LVal p) * t ^ n) =
        (∑' n : ℕ, LPartial p n * t ^ n) - (∑' n : ℕ, LVal p * t ^ n) := by
      simp_rw [sub_mul]; exact hL.tsum_sub hV
    rw [hsub, tsum_mul_left, mul_sub]
    have : (1 - t) * (LVal p * ∑' n : ℕ, t ^ n) = LVal p := by
      rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
    linarith
  rw [hrew, abs_mul, abs_of_pos h1t]
  rw [← hsum_diff.sum_add_tsum_nat_add N₀]
  have hhead : |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n| ≤ C := by
    calc
      |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n|
          ≤ ∑ n ∈ Finset.range N₀, |(LPartial p n - LVal p) * t ^ n| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N₀, |LPartial p n - LVal p| := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
            have htpow : t ^ n ≤ 1 := pow_le_one₀ ht0 ht1.le
            nlinarith [abs_nonneg (LPartial p n - LVal p)]
  have htail_bound_pt : ∀ k : ℕ, |(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤ (ε / 2) * t ^ k := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
    have hk := hN₀ (k + N₀) (by omega)
    rw [Real.dist_eq] at hk
    have hpow : t ^ (k + N₀) ≤ t ^ k := by
      rw [pow_add]; nlinarith [pow_nonneg ht0 k, pow_le_one₀ ht0 ht1.le (n := N₀)]
    nlinarith [pow_nonneg ht0 (k + N₀)]
  have htail_sum : Summable (fun k : ℕ => ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa only [Real.norm_eq_abs] using htail_bound_pt k)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left (ε / 2))
  have htail : |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤
      (ε / 2) * ∑' k : ℕ, t ^ k := by
    calc
      |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
          = ‖∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' k : ℕ, (ε / 2) * t ^ k :=
            htail_sum.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using htail_bound_pt k)
              ((summable_geometric_of_lt_one ht0 ht1).mul_left _)
      _ = (ε / 2) * ∑' k : ℕ, t ^ k := tsum_mul_left
  have htri := abs_add_le (∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n)
    (∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀))
  have htail_mul : (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) = ε / 2 := by
    rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
  have hhead_mul : (1 - t) * C < ε / 2 := by
    have hlt1 : 1 - t < ε / (2 * (C + 1)) := lt_of_lt_of_le (by linarith) (min_le_right _ _)
    have hmul : (1 - t) * (C + 1) < ε / 2 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by linarith)).mp hlt1
      linarith
    nlinarith
  calc
    (1 - t) * |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n +
        ∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
        ≤ (1 - t) * (C + (ε / 2) * ∑' k : ℕ, t ^ k) :=
          mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hhead htail)) h1t.le
    _ = (1 - t) * C + (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma one_sub_eC_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - eC x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re, eC_re]
  have hcos : Real.cos (2 * π * x) < 1 := by
    by_contra h
    have hge : 1 ≤ Real.cos (2 * π * x) := not_lt.mp h
    have heq : Real.cos (2 * π * x) = 1 := le_antisymm (Real.cos_le_one _) hge
    rw [Real.cos_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hkx : (k : ℝ) = x := by nlinarith [Real.pi_pos]
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  linarith

lemma neg_log_one_sub_eC_im {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-Complex.log (1 - eC x)).im = π / 2 - π * x := by
  rw [Complex.neg_im, Complex.log_im]
  set θ : ℝ := π * x
  have hθ0 : 0 < θ := mul_pos Real.pi_pos hx0
  have hθ1 : θ < π := by nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hfac : 1 - eC x = ((2 * Real.sin θ : ℝ) : ℂ) * Complex.exp (((θ - π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [eC_eq_cos_add_sin_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have h2 : 2 * π * x = 2 * θ := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero]
      nlinarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_sub]
      ring
  rw [hfac, Complex.arg_real_mul _ (by linarith), Complex.arg_exp_mul_I]
  have hmem : θ - π / 2 ∈ Set.Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem]
  simp only [θ]; ring

lemma sineGauss_mul_LVal (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    sineGauss p * LVal p = -(π / p) * ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hFt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      sineGauss p * abelF p t =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (legendreSym p a : ℝ) * (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im := by
    intro t ⟨ht0, ht1⟩
    rw [abelF, ← tsum_mul_left]
    have hterm : ∀ n : ℕ,
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n) =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
      intro n
      have hs := sineGauss_shift p h8 (n : ℤ)
      calc
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n)
            = ((legendreSym p n : ℝ) * sineGauss p) * (t ^ n / n) := by ring
        _ = (∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * Real.sin (2 * π * (n * a : ℤ) / p)) * (t ^ n / n) := by
            rw [← hs]
        _ = ∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    have hsum_a : ∀ a ∈ Finset.Icc 1 (p - 1),
        Summable (fun n : ℕ => (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n))) := by
      intro a _
      refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
        (summable_geometric_of_lt_one ht0.le ht1) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0.le n)]
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hchi := abs_legendreSym_le_one p (a : ℤ)
        have hsin : |Real.sin (2 * π * (n * a : ℤ) / p)| ≤ 1 := Real.abs_sin_le_one _
        have hdiv : t ^ n / |(n : ℝ)| ≤ t ^ n := by
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
          exact div_le_self (pow_nonneg ht0.le n) hn1
        have hprod : |(legendreSym p a : ℝ)| * |Real.sin (2 * π * (n * a : ℤ) / p)| ≤ 1 := by
          nlinarith [abs_nonneg (legendreSym p a : ℝ), abs_nonneg (Real.sin (2 * π * (n * a : ℤ) / p))]
        nlinarith [pow_nonneg ht0.le n, div_nonneg (pow_nonneg ht0.le n) (abs_nonneg (n : ℝ))]
    rw [Summable.tsum_finsetSum hsum_a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_left]
    congr 1
    set z : ℂ := (t : ℂ) * eC ((a : ℝ) / p)
    have hznorm : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, norm_eC, mul_one]
      exact ht1
    have hlog := Complex.hasSum_taylorSeries_neg_log hznorm
    have him : ∑' n : ℕ, (z ^ n / (n : ℂ)).im = (-Complex.log (1 - z)).im := by
      simpa only [Complex.imCLM_apply] using (Complex.imCLM.hasSum hlog).tsum_eq
    rw [← him]
    refine tsum_congr fun n => ?_
    simp only [z, mul_pow, ← eC_nat_mul]
    rw [show ((t : ℂ) ^ n * eC ((n : ℕ) * ((a : ℝ) / p))) / (n : ℂ) =
      (((t ^ n / n : ℝ) : ℂ)) * eC ((n : ℕ) * ((a : ℝ) / p)) by push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eC_im]
    rw [mul_comm]; congr 2; push_cast; ring
  have hlim_lhs : Tendsto (fun t => sineGauss p * abelF p t) (𝓝[<] 1) (𝓝 (sineGauss p * LVal p)) :=
    (tendsto_abelF p h8).const_mul (sineGauss p)
  have hlim_rhs : Tendsto
      (fun t : ℝ => ∑ a ∈ Finset.Icc 1 (p - 1),
        (legendreSym p a : ℝ) * (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
      (𝓝[<] 1)
      (𝓝 (∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    simp only [Finset.mem_Icc] at ha
    have ha0 : 0 < (a : ℝ) / p := div_pos (Nat.cast_pos.mpr (by omega)) hp_pos
    have ha1 : (a : ℝ) / p < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show a < p by omega)
    have hslit := one_sub_eC_mem_slitPlane ha0 ha1
    have hcont : ContinuousAt (fun t : ℝ => (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) 1 :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have h2 : ContinuousAt Complex.log ((1 : ℂ) - ((1 : ℝ) : ℂ) * eC ((a : ℝ) / p)) := by
        simpa only [Complex.ofReal_one, one_mul] using continuousAt_clog hslit
      have h3 : ContinuousAt (fun t : ℝ => Complex.log ((1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p))) 1 :=
        ContinuousAt.comp (g := Complex.log) (f := fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) h2 h1
      exact Complex.continuous_im.continuousAt.comp h3.neg
    have htend : Tendsto (fun t : ℝ => (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
        (𝓝[<] 1) (𝓝 (π / 2 - π * ((a : ℝ) / p))) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa [one_mul, neg_log_one_sub_eC_im ha0 ha1] using h
    exact htend.const_mul _
  have heq : sineGauss p * LVal p =
      ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) := by
    refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hFt t ht
  rw [heq]
  have hsum_split : ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) =
      (π / 2) * ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) -
      (π / p) * ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => by ring
    · refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum_split, sum_legendre_Icc_eq_zero p h8, mul_zero, zero_sub]
  ring


end ClassSeven

namespace ClassSevenForms

open Finset

/-- Reduced primitive positive definite forms of discriminant `-p`. -/
noncomputable def RedForms (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (1 : ℤ) p).filter fun t =>
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1)

/-- Positive definite integer binary quadratic form of discriminant `-p`. -/
def IsPosForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ)

/-- Reduced positive definite form of discriminant `-p`. -/
def IsRedForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  IsPosForm p f ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧ ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

/-- Evaluate `a x^2 + b x y + c y^2`. -/
def evalForm (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- Action of `M = [[α, β], [γ, δ]]` on `f = (a, b, c)`. -/
def actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) : ℤ × ℤ × ℤ :=
  (evalForm f α γ,
   2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ,
   evalForm f β δ)

lemma evalForm_actForm (f : ℤ × ℤ × ℤ) (α β γ δ x y : ℤ) :
    evalForm (actForm f α β γ δ) x y = evalForm f (α * x + β * y) (γ * x + δ * y) := by
  simp only [actForm, evalForm]; ring

lemma disc_actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    (actForm f α β γ δ).2.1 ^ 2 - 4 * (actForm f α β γ δ).1 * (actForm f α β γ δ).2.2 =
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  simp only [actForm, evalForm]
  have h : (2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ) ^ 2 -
      4 * (f.1 * α ^ 2 + f.2.1 * α * γ + f.2.2 * γ ^ 2) *
        (f.1 * β ^ 2 + f.2.1 * β * δ + f.2.2 * δ ^ 2) =
      (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * (α * δ - β * γ) ^ 2 := by ring
  rw [h, hdet, one_pow, mul_one]

lemma actForm_comp (f : ℤ × ℤ × ℤ) (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℤ) :
    actForm (actForm f α₁ β₁ γ₁ δ₁) α₂ β₂ γ₂ δ₂ =
      actForm f (α₁ * α₂ + β₁ * γ₂) (α₁ * β₂ + β₁ * δ₂)
                (γ₁ * α₂ + δ₁ * γ₂) (γ₁ * β₂ + δ₁ * δ₂) := by
  simp only [actForm, evalForm]; ext <;> ring

lemma actForm_id (f : ℤ × ℤ × ℤ) : actForm f 1 0 0 1 = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_neg_id (f : ℤ × ℤ × ℤ) : actForm f (-1) 0 0 (-1) = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_inv_cancel (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    actForm (actForm f α β γ δ) δ (-β) (-γ) α = f := by
  rw [actForm_comp]
  have h1 : α * δ + β * (-γ) = 1 := by linarith
  have h2 : α * (-β) + β * α = 0 := by ring
  have h3 : γ * δ + δ * (-γ) = 0 := by ring
  have h4 : γ * (-β) + δ * α = 1 := by linarith
  rw [h1, h2, h3, h4, actForm_id]

lemma evalForm_pos_of_posForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsPosForm p f) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < evalForm f x y := by
  have hid : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    simp only [evalForm]; nlinarith [hf.2]
  have hpos : 0 < (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hf.1.ne') hx)
      · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Int.natCast_pos.mpr hp) (sq_pos_of_ne_zero hy0)
        nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
    · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Int.natCast_pos.mpr hp) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  nlinarith [hf.1]

lemma actForm_isPosForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsPosForm p f) (hdet : α * δ - β * γ = 1) :
    IsPosForm p (actForm f α β γ δ) := by
  refine ⟨?_, ?_⟩
  · have hne : α ≠ 0 ∨ γ ≠ 0 := by
      by_contra h
      have h1 : α = 0 := not_not.mp (not_or.mp h).1
      have h2 : γ = 0 := not_not.mp (not_or.mp h).2
      rw [h1, h2] at hdet; norm_num at hdet
    exact evalForm_pos_of_posForm hp hf hne
  · rw [disc_actForm f α β γ δ hdet, hf.2]

lemma isPosForm_c_pos {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) : 0 < f.2.2 := by
  have : 4 * f.1 * f.2.2 = f.2.1 ^ 2 + (p : ℤ) := by linarith [hf.2]
  have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  nlinarith [hf.1, sq_nonneg f.2.1]

lemma isPosForm_gcd_eq_one {p : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1 := by
  set d : ℕ := Int.gcd (Int.gcd f.1 f.2.1) f.2.2
  have hd_ab : (d : ℤ) ∣ Int.gcd f.1 f.2.1 := Int.gcd_dvd_left _ _
  have hd_c : (d : ℤ) ∣ f.2.2 := Int.gcd_dvd_right _ _
  have hd_a : (d : ℤ) ∣ f.1 := dvd_trans hd_ab (Int.gcd_dvd_left _ _)
  have hd_b : (d : ℤ) ∣ f.2.1 := dvd_trans hd_ab (Int.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ := hd_a
  obtain ⟨b', hb'⟩ := hd_b
  obtain ⟨c', hc'⟩ := hd_c
  have hdsq : (d : ℤ) ^ 2 ∣ (p : ℤ) := by
    refine ⟨4 * a' * c' - b' ^ 2, ?_⟩
    have := hf.2; rw [ha', hb', hc'] at this; linarith
  have hdsq_nat : d ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hdsq)
  rcases hp.eq_one_or_self_of_dvd d (dvd_trans (dvd_pow_self d (by norm_num)) hdsq_nat) with h1 | hdp
  · exact h1
  · exfalso; rw [hdp] at hdsq_nat
    have := Nat.le_of_dvd hp.pos hdsq_nat
    nlinarith [hp.two_le]

lemma mem_RedForms_iff {p : ℕ} (hp : p.Prime) (f : ℤ × ℤ × ℤ) :
    f ∈ RedForms p ↔ IsRedForm p f := by
  rcases f with ⟨a, b, c⟩
  simp only [RedForms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, IsRedForm, IsPosForm]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba, hac, _, hbdry⟩
    exact ⟨⟨by omega, hdisc⟩, hba, hac, hbdry⟩
  · rintro ⟨⟨ha0, hdisc⟩, hba, hac, hbdry⟩
    have hc0 : 0 < c := isPosForm_c_pos hp.pos (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hgcd := isPosForm_gcd_eq_one hp (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hba2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha0]; exact hba)
    have ha_le : a ≤ p := by
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      nlinarith
    have hb_lo : -(p : ℤ) ≤ b := by have := abs_le.mp hba; omega
    have hb_hi : b ≤ p := by have := abs_le.mp hba; omega
    have hc_le : c ≤ p := by
      have : 4 * a * c = b ^ 2 + (p : ℤ) := by linarith
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      have : 4 * c ≤ 4 * a * c := by nlinarith
      nlinarith
    exact ⟨⟨⟨by omega, ha_le⟩, ⟨hb_lo, hb_hi⟩, ⟨by omega, hc_le⟩⟩, hdisc, hba, hac, hgcd, hbdry⟩

/-- Every positive definite form of discriminant `-p` is `SL₂(ℤ)`-equivalent to a reduced form. -/
theorem exists_redForm_equiv {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) := by
  suffices ∀ (n : ℕ) (f : ℤ × ℤ × ℤ), f.1.toNat = n → IsPosForm p f →
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) by
    exact this f.1.toNat f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hfn hf
    rcases f with ⟨a, b, c⟩
    simp only [IsPosForm] at hf
    set k : ℤ := (a - b) / (2 * a)
    set b1 : ℤ := b + 2 * a * k
    have hT_det : (1 : ℤ) * 1 - k * 0 = 1 := by ring
    set f1 := actForm (a, b, c) 1 k 0 1
    have hf1 : IsPosForm p f1 := actForm_isPosForm hp hf hT_det
    set c1 : ℤ := f1.2.2
    have hf1_eq : f1 = (a, b1, c1) := by
      simp only [f1, actForm, evalForm, b1, c1]; ext <;> ring
    have hb1_bounds : -a < b1 ∧ b1 ≤ a := by
      have h2a : 0 < 2 * a := by linarith [hf.1]
      have hrem := Int.emod_nonneg (a - b) h2a.ne'
      have hlt := Int.emod_lt_of_pos (a - b) h2a
      have hdiv := Int.mul_ediv_add_emod (a - b) (2 * a)
      have hb1_eq : b1 = a - (a - b) % (2 * a) := by simp only [b1, k]; linarith
      omega
    have hb1_abs : |b1| ≤ a := abs_le.mpr ⟨by omega, hb1_bounds.2⟩
    have hc1_pos : 0 < c1 := isPosForm_c_pos hp hf1
    by_cases hac : a ≤ c1
    · by_cases hflip : a = c1 ∧ b1 < 0
      · refine ⟨k, -1, 1, 0, by ring, ?_⟩
        have hcomp : actForm (a, b, c) k (-1) 1 0 = actForm f1 0 (-1) 1 0 := by
          simp only [f1, actForm_comp]; congr 1 <;> ring
        have hS : actForm f1 0 (-1) 1 0 = (c1, -b1, a) := by
          rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
        rw [hcomp, hS]
        refine ⟨⟨hc1_pos, ?_⟩, ?_, ?_, ?_⟩
        · dsimp only; have := hf1.2; rw [hf1_eq] at this; linarith
        · dsimp only; rw [abs_neg]; omega
        · dsimp only; omega
        · dsimp only; intro _; omega
      · refine ⟨1, k, 0, 1, hT_det, ?_⟩
        change IsRedForm p f1
        rw [hf1_eq]
        refine ⟨by rwa [← hf1_eq], hb1_abs, hac, ?_⟩
        dsimp only
        rintro (habs | heq)
        · rcases (abs_eq hf.1.le).mp habs with hpos | hneg <;> omega
        · by_contra hlt; exact hflip ⟨heq, not_le.mp hlt⟩
    · have hc1_lt : c1 < a := not_le.mp hac
      have hS_det : (0 : ℤ) * 0 - (-1) * 1 = 1 := by ring
      set f2 := actForm f1 0 (-1) 1 0
      have hf2 : IsPosForm p f2 := actForm_isPosForm hp hf1 hS_det
      have hf2_eq : f2 = (c1, -b1, a) := by
        simp only [f2]; rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
      have hlt_nat : f2.1.toNat < n := by rw [hf2_eq]; simp only; omega
      obtain ⟨α₂, β₂, γ₂, δ₂, hdet₂, hred₂⟩ := ih f2.1.toNat hlt_nat f2 rfl hf2
      refine ⟨k * α₂ + (-1) * γ₂, k * β₂ + (-1) * δ₂, α₂, β₂, ?_, ?_⟩
      · linear_combination hdet₂
      · have hcomp : actForm (a, b, c) (k * α₂ + (-1) * γ₂) (k * β₂ + (-1) * δ₂) α₂ β₂ =
            actForm f2 α₂ β₂ γ₂ δ₂ := by
          simp only [f2, f1, actForm_comp]; congr 1 <;> ring
        rw [hcomp]; exact hred₂

lemma evalForm_ge_c_of_redForm {p : ℕ} {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (hy : y ≠ 0) : f.2.2 ≤ evalForm f x y := by
  rcases f with ⟨a, b, c⟩
  simp only [IsRedForm, IsPosForm, evalForm] at hf ⊢
  have ha0 : 0 < a := hf.1.1
  have hba : |b| ≤ a := hf.2.1
  have hac : a ≤ c := hf.2.2.1
  have hxy : -(|b| * |x| * |y|) ≤ b * x * y := by
    have h1 := neg_abs_le (b * x * y); rw [abs_mul, abs_mul] at h1; exact h1
  have hba_xy : |b| * |x| * |y| ≤ a * |x| * |y| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy
  have hy2_ge : 1 ≤ |y| ^ 2 := by nlinarith
  by_cases hle : |x| ≤ |y|
  · have h1 : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 ≥ a := by
      have hid : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 =
          a * (|y| - |x|) ^ 2 + a * |x| * |y| := by ring
      have hsq : 0 ≤ a * (|y| - |x|) ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
      by_cases hx0 : |x| = 0
      · rw [hx0]; nlinarith
      · have hx1 : 1 ≤ |x| := by omega
        have hprod : 1 ≤ |x| * |y| := by nlinarith
        nlinarith
    have h2 : (c - a) * |y| ^ 2 ≥ c - a := by nlinarith
    nlinarith
  · have h1 : |y| ≤ |x| := by omega
    have h2 : 0 ≤ a * |x| * (|x| - |y|) := mul_nonneg (mul_nonneg ha0.le hx_nn) (by omega)
    have h3 : c ≤ c * |y| ^ 2 := by nlinarith
    nlinarith

lemma redForm_equiv_eq_and_unit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsRedForm p f) (hf' : IsRedForm p f')
    (hdet : α * δ - β * γ = 1) (hact : actForm f α β γ δ = f') :
    f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
  have hmain : ∀ {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ},
      IsRedForm p f → IsRedForm p f' →
      α * δ - β * γ = 1 → actForm f α β γ δ = f' → f'.1 ≤ f.1 →
      f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
    intro f f' α β γ δ hf hf' hdet hact hle
    rcases f with ⟨a, b, c⟩
    rcases f' with ⟨a', b', c'⟩
    have ha'_eq : evalForm (a, b, c) α γ = a' := by
      have := congrArg Prod.fst hact; simpa [actForm] using this
    have hb'_eq : 2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = b' := by
      have := congrArg (fun t => t.2.1) hact; simpa [actForm] using this
    have hc'_eq : evalForm (a, b, c) β δ = c' := by
      have := congrArg (fun t => t.2.2) hact; simpa [actForm] using this
    by_cases hγ : γ = 0
    · subst hγ
      have hαδ : α * δ = 1 := by linarith
      have hα_cases : (α = 1 ∧ δ = 1) ∨ (α = -1 ∧ δ = -1) :=
        Int.mul_eq_one_iff_eq_one_or_neg_one.mp hαδ
      have ha_eq : a' = a := by
        rw [← ha'_eq, evalForm]
        rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
      have hβ0 : β = 0 := by
        have hb_rel : b' = b + 2 * a * (α * β) := by
          rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        have ha0 : 0 < a := hf.1.1
        have hba : |b| ≤ a := hf.2.1
        have hba' : |b'| ≤ a := by rw [← ha_eq]; exact hf'.2.1
        have hb_gt : -a < b := by
          have := abs_le.mp hba
          by_contra h
          have hneg : b = -a := by omega
          have h0 : 0 ≤ b := hf.2.2.2 (Or.inl (by rw [hneg, abs_neg, abs_of_pos ha0]))
          omega
        have hb'_gt : -a < b' := by
          have := abs_le.mp hba'
          by_contra h
          have hneg : b' = -a := by omega
          have h0 : 0 ≤ b' := hf'.2.2.2 (Or.inl (by rw [hneg, ha_eq, abs_neg, abs_of_pos ha0]))
          omega
        have hdiff : |b' - b| < 2 * a := by
          have := abs_le.mp hba; have := abs_le.mp hba'; rw [abs_lt]; omega
        have hαβ0 : α * β = 0 := by
          have h1 : |2 * a * (α * β)| < 2 * a := by
            have : b' - b = 2 * a * (α * β) := by linarith
            rwa [← this]
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)] at h1
          have h2 : |α * β| < 1 := by nlinarith
          have h3 : 0 ≤ |α * β| := abs_nonneg _
          exact abs_eq_zero.mp (by omega)
        rcases mul_eq_zero.mp hαβ0 with hα0 | hβ
        · rcases hα_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · exact hβ
      subst hβ0
      rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [actForm_id] at hact; exact ⟨hact.symm, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · rw [actForm_neg_id] at hact; exact ⟨hact.symm, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exfalso
      have hge := evalForm_ge_c_of_redForm (x := α) hf hγ
      dsimp only at hge hle
      have hac : a ≤ c := hf.2.2.1
      have ha_eq_c : a = c := by omega
      have ha'_eq_a : a' = a := by omega
      have ha0 : 0 < a := hf.1.1
      have hb_nn : 0 ≤ b := hf.2.2.2 (Or.inr ha_eq_c)
      have hb_pos : 0 < b := by
        by_contra h
        have hb0 : b = 0 := by omega
        have h4 : 4 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hb0, ← ha_eq_c] at hdisc; nlinarith
        have h2nat : 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨2 * a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2nat with h1 | h2p <;> omega
      have hb_lt : b < a := by
        have hle_b : b ≤ a := (abs_le.mp hf.2.1).2
        by_contra h
        have hba : b = a := by omega
        have h3 : 3 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hba, ← ha_eq_c] at hdisc; nlinarith
        have h3nat : 3 ∣ p := Int.natCast_dvd_natCast.mp ⟨a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 3 h3nat with h1 | h3p <;> omega
      have hα0 : α = 0 := by
        by_contra hα_ne
        have hα1 : 1 ≤ |α| := Int.one_le_abs hα_ne
        have hγ1 : 1 ≤ |γ| := Int.one_le_abs hγ
        have hxy : -(b * |α| * |γ|) ≤ b * α * γ := by
          have h1 := neg_abs_le (b * α * γ)
          rw [abs_mul, abs_mul, abs_of_pos hb_pos] at h1; exact h1
        have hstrict : a < evalForm (a, b, c) α γ := by
          simp only [evalForm, ← ha_eq_c]
          have hsq1 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
          have hsq2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
          have hsq_nn : 0 ≤ (|α| - |γ|) ^ 2 := sq_nonneg _
          have hprod : 1 ≤ |α| * |γ| := by nlinarith
          nlinarith
        omega
      subst hα0
      have hβγ : β * γ = -1 := by linarith
      have hb'_rel : b' = -b + 2 * a * (γ * δ) := by
        rw [← ha_eq_c] at hb'_eq
        linear_combination -hb'_eq + b * hβγ
      have hba' : |b'| ≤ a := by rw [← ha'_eq_a]; exact hf'.2.1
      have hγδ0 : γ * δ = 0 := by
        have hbounds := abs_le.mp hba'
        by_cases hpos : 1 ≤ γ * δ
        · have : 2 * a * (γ * δ) ≥ 2 * a := by nlinarith
          omega
        · by_cases hneg : γ * δ ≤ -1
          · have : 2 * a * (γ * δ) ≤ -2 * a := by nlinarith
            omega
          · omega
      have hδ0 : δ = 0 := (mul_eq_zero.mp hγδ0).resolve_left hγ
      subst hδ0
      have hb'_eq_neg : b' = -b := by linarith
      have hc'_eq_a : c' = a := by
        rw [← hc'_eq, evalForm]
        have hβ_sq : β ^ 2 = 1 := by
          rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp hβγ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
        rw [hβ_sq]; ring
      have hb'_nn : 0 ≤ b' := hf'.2.2.2 (Or.inr (show a' = c' by omega))
      omega
  by_cases hle : f'.1 ≤ f.1
  · exact hmain hf hf' hdet hact hle
  · have hdet_inv : δ * α - (-β) * (-γ) = 1 := by linarith
    have hact_inv : actForm f' δ (-β) (-γ) α = f := by
      rw [← hact]; exact actForm_inv_cancel f α β γ δ hdet
    obtain ⟨heq, hunit⟩ := hmain hf' hf hdet_inv hact_inv (by omega)
    refine ⟨heq.symm, ?_⟩
    rcases hunit with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

/-! ### Representation sets and bijection for primitive representations -/

/-- All representations `(f, (x, y))` of `n` by reduced forms of discriminant `-p`. -/
noncomputable def repSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (RedForms p ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
      Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter fun t =>
    evalForm t.1 t.2.1 t.2.2 = (n : ℤ)

/-- Primitive representations `(f, (x, y))` of `n` (`gcd(x, y) = 1`). -/
noncomputable def primRepSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (repSet p n).filter fun t => Int.gcd t.2.1 t.2.2 = 1

/-- Roots `b ∈ [0, 2n)` of `b^2 + p ≡ 0 (mod 4n)`. -/
def quadRootSet (p n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter fun b => 4 * n ∣ b ^ 2 + p

lemma rep_coords_bound {p n : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (heval : evalForm f x y = (n : ℤ)) :
    |x| ≤ 2 * (n : ℤ) ∧ |y| ≤ 2 * (n : ℤ) := by
  have hmem := (mem_RedForms_iff hp f).mpr hf
  simp only [RedForms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  have ha_le : f.1 ≤ p := hmem.1.1.2
  have hc_le : f.2.2 ≤ p := hmem.1.2.2.2
  have hpy : (p : ℤ) * y ^ 2 ≤ 4 * f.1 * (n : ℤ) := by
    have : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  have hpx : (p : ℤ) * x ^ 2 ≤ 4 * f.2.2 * (n : ℤ) := by
    have : 4 * f.2.2 * evalForm f x y = (f.2.1 * x + 2 * f.2.2 * y) ^ 2 + (p : ℤ) * x ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (f.2.1 * x + 2 * f.2.2 * y)]
  have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hy2 : y ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  have hx2 : x ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  constructor
  · have : |x| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hx2 ⊢; nlinarith [sq_nonneg x]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg x]
  · have : |y| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hy2 ⊢; nlinarith [sq_nonneg y]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg y]

lemma mem_repSet_iff {p n : ℕ} (hp : p.Prime) (t : (ℤ × ℤ × ℤ) × ℤ × ℤ) :
    t ∈ repSet p n ↔ t.1 ∈ RedForms p ∧ evalForm t.1 t.2.1 t.2.2 = (n : ℤ) := by
  simp only [repSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hf, _, _⟩, hev⟩; exact ⟨hf, hev⟩
  · rintro ⟨hf, hev⟩
    have hb := rep_coords_bound hp ((mem_RedForms_iff hp t.1).mp hf) hev
    exact ⟨⟨hf, abs_le.mp hb.1, abs_le.mp hb.2⟩, hev⟩

theorem primRepSet_card_eq_two_mul_quadRootSet_card {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : 0 < n) :
    (primRepSet p n).card = 2 * (quadRootSet p n).card := by
  have hbez : ∀ (x y : ℤ), Int.gcd x y = 1 → ∃ β δ : ℤ, x * δ - β * y = 1 := by
    intro x y h
    refine ⟨-Int.gcdB x y, Int.gcdA x y, ?_⟩
    have := Int.gcd_eq_gcd_ab x y
    rw [h] at this; push_cast at this; linarith
  let φ : ((ℤ × ℤ × ℤ) × ℤ × ℤ) → ℕ := fun t =>
    if h : Int.gcd t.2.1 t.2.2 = 1 then
      let β := (hbez t.2.1 t.2.2 h).choose
      let δ := (hbez t.2.1 t.2.2 h).choose_spec.choose
      (((actForm t.1 t.2.1 β t.2.2 δ).2.1) % (2 * (n : ℤ))).toNat
    else 0
  have hφ_indep : ∀ (f : ℤ × ℤ × ℤ) (x y β₁ δ₁ β₂ δ₂ : ℤ),
      evalForm f x y = (n : ℤ) →
      x * δ₁ - β₁ * y = 1 → x * δ₂ - β₂ * y = 1 →
      (actForm f x β₁ y δ₁).2.1 % (2 * (n : ℤ)) =
        (actForm f x β₂ y δ₂).2.1 % (2 * (n : ℤ)) := by
    intro f x y β₁ δ₁ β₂ δ₂ hev hd1 hd2
    set k : ℤ := δ₁ * β₂ - β₁ * δ₂
    have hβ2 : β₂ = β₁ + k * x := by simp only [k]; linear_combination -β₂ * hd1 + β₁ * hd2
    have hδ2 : δ₂ = δ₁ + k * y := by simp only [k]; linear_combination -δ₂ * hd1 + δ₁ * hd2
    have hshift : (actForm f x β₂ y δ₂).2.1 = (actForm f x β₁ y δ₁).2.1 + 2 * (n : ℤ) * k := by
      rw [hβ2, hδ2]; simp only [actForm, evalForm] at hev ⊢; linear_combination 2 * k * hev
    rw [hshift]; simp [Int.add_mul_emod_self_left]
  have hφ_mem : ∀ t ∈ primRepSet p n, φ t ∈ quadRootSet p n := by
    intro t ht
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    have hred := (mem_RedForms_iff hp t.1).mp hf
    simp only [φ, dif_pos hgcd]
    set β := (hbez t.2.1 t.2.2 hgcd).choose
    set δ := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose
    have hdet : t.2.1 * δ - β * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose_spec
    set f' := actForm t.1 t.2.1 β t.2.2 δ
    have hdisc : f'.2.1 ^ 2 - 4 * (n : ℤ) * f'.2.2 = -(p : ℤ) := by
      have h1 := disc_actForm t.1 t.2.1 β t.2.2 δ hdet
      have hf1 : f'.1 = (n : ℤ) := hev
      change f'.2.1 ^ 2 - 4 * f'.1 * f'.2.2 = t.1.2.1 ^ 2 - 4 * t.1.1 * t.1.2.2 at h1
      rw [hf1, hred.1.2] at h1; exact h1
    set r : ℤ := f'.2.1 % (2 * (n : ℤ))
    have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2n_pos.ne'
    have hr_lt : r < 2 * (n : ℤ) := Int.emod_lt_of_pos _ h2n_pos
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hcast : ((r.toNat : ℤ)) = r := Int.toNat_of_nonneg hr_nn
    have h4n_dvd : (4 * (n : ℤ)) ∣ r ^ 2 + (p : ℤ) := by
      set q : ℤ := f'.2.1 / (2 * (n : ℤ))
      have hq : f'.2.1 = 2 * (n : ℤ) * q + r := by
        simp only [q, r]; linarith [Int.mul_ediv_add_emod f'.2.1 (2 * (n : ℤ))]
      refine ⟨f'.2.2 - (n : ℤ) * q ^ 2 - q * r, ?_⟩
      rw [hq] at hdisc; linarith
    exact Int.natCast_dvd_natCast.mp (by push_cast; rwa [hcast])
  rw [Finset.card_eq_sum_card_fiberwise hφ_mem]
  have hfiber : ∀ b ∈ quadRootSet p n, ({t ∈ primRepSet p n | φ t = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hb_lt, ⟨c_nat, hc_nat⟩⟩ := hb
    have hpos : IsPosForm p ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
      refine ⟨by omega, ?_⟩
      have hz : ((b ^ 2 + p : ℕ) : ℤ) = ((4 * n * c_nat : ℕ) : ℤ) := congrArg Nat.cast hc_nat
      push_cast at hz; linarith
    obtain ⟨α, β, γ, δ, hdet, hred⟩ := exists_redForm_equiv hp.pos hpos
    set f := actForm ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ
    have hf_mem : f ∈ RedForms p := (mem_RedForms_iff hp f).mpr hred
    have hinv_det : δ * α - (-β) * (-γ) = 1 := by linarith
    have hinv_act : actForm f δ (-β) (-γ) α = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) :=
      actForm_inv_cancel ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ hdet
    set t₁ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (δ, -γ))
    set t₂ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (-δ, γ))
    have ht1_ne_t2 : t₁ ≠ t₂ := by
      intro heq
      have h1 : δ = -δ := congrArg (fun t => t.2.1) heq
      have h2 : -γ = γ := congrArg (fun t => t.2.2) heq
      have hδ0 : δ = 0 := by omega
      have hγ0 : γ = 0 := by omega
      rw [hδ0, hγ0] at hdet; norm_num at hdet
    have hgcd_d_g : Int.gcd δ (-γ) = 1 := by
      have hdvd : ((Int.gcd δ (-γ) : ℕ) : ℤ) ∣ 1 := by
        rw [← hinv_det]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left δ (-γ)) α)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right δ (-γ)) (-β))
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
    have ht1_mem : t₁ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp]
      have hev1 : evalForm f δ (-γ) = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev1⟩, hgcd_d_g⟩, ?_⟩
      change (if h : Int.gcd δ (-γ) = 1 then _ else 0) = b
      rw [dif_pos hgcd_d_g]
      dsimp only
      have hmod := hφ_indep f δ (-γ)
        ((hbez δ (-γ) hgcd_d_g).choose) ((hbez δ (-γ) hgcd_d_g).choose_spec.choose)
        (-β) α hev1 ((hbez δ (-γ) hgcd_d_g).choose_spec.choose_spec) hinv_det
      rw [hmod, hinv_act]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hbmod]; omega
    have hgcd_neg : Int.gcd (-δ) γ = 1 := by
      have : Int.gcd (-δ) γ = Int.gcd δ (-γ) := by simp [Int.gcd]
      rw [this]; exact hgcd_d_g
    have ht2_mem : t₂ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp]
      have hinv_act2 : actForm f (-δ) β γ (-α) = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
        rw [← actForm_neg_id f, actForm_comp]
        convert hinv_act using 1; ring
      have hev2 : evalForm f (-δ) γ = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act2; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev2⟩, hgcd_neg⟩, ?_⟩
      change (if h : Int.gcd (-δ) γ = 1 then _ else 0) = b
      rw [dif_pos hgcd_neg]
      dsimp only
      have hdet2 : (-δ) * (-α) - β * γ = 1 := by linarith
      have hmod := hφ_indep f (-δ) γ
        ((hbez (-δ) γ hgcd_neg).choose) ((hbez (-δ) γ hgcd_neg).choose_spec.choose)
        β (-α) hev2 ((hbez (-δ) γ hgcd_neg).choose_spec.choose_spec) hdet2
      rw [hmod, hinv_act2]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hbmod]; omega
    have hset_eq : ({t ∈ primRepSet p n | φ t = b} : Finset _) = {t₁, t₂} := by
      ext t
      constructor
      · intro ht
        simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp] at ht
        rcases ht with ⟨⟨⟨hft_mem, hevt⟩, hgcd_t⟩, hφt⟩
        have hred_t := (mem_RedForms_iff hp t.1).mp hft_mem
        simp only [φ, dif_pos hgcd_t] at hφt
        set βt := (hbez t.2.1 t.2.2 hgcd_t).choose
        set δt := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose
        have hdet_t : t.2.1 * δt - βt * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose_spec
        set ft := actForm t.1 t.2.1 βt t.2.2 δt
        have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
        have hft_mod : ft.2.1 % (2 * (n : ℤ)) = (b : ℤ) := by
          have hnn := Int.emod_nonneg ft.2.1 h2n_pos.ne'; omega
        set q : ℤ := ft.2.1 / (2 * (n : ℤ))
        have hft_b : ft.2.1 = (b : ℤ) + 2 * (n : ℤ) * q := by
          simp only [q]; linarith [Int.mul_ediv_add_emod ft.2.1 (2 * (n : ℤ))]
        set β' := βt + (-q) * t.2.1
        set δ' := δt + (-q) * t.2.2
        have hdet' : t.2.1 * δ' - β' * t.2.2 = 1 := by simp only [β', δ']; linear_combination hdet_t
        have hact' : actForm t.1 t.2.1 β' t.2.2 δ' = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
          have hcomp : actForm t.1 t.2.1 β' t.2.2 δ' = actForm ft 1 (-q) 0 1 := by
            simp only [ft, actForm_comp, β', δ']; congr 1 <;> ring
          have h1 : (actForm t.1 t.2.1 β' t.2.2 δ').1 = (n : ℤ) := hevt
          have h2 : (actForm t.1 t.2.1 β' t.2.2 δ').2.1 = (b : ℤ) := by
            rw [hcomp]; simp only [actForm, evalForm]
            have hft1 : ft.1 = (n : ℤ) := hevt
            rw [hft1, hft_b]; ring
          have hdisc' := disc_actForm t.1 t.2.1 β' t.2.2 δ' hdet'
          rw [h1, h2, hred_t.1.2] at hdisc'
          have h3 : (actForm t.1 t.2.1 β' t.2.2 δ').2.2 = (c_nat : ℤ) := by
            have := hpos.2; nlinarith
          exact Prod.ext h1 (Prod.ext h2 h3)
        set M11 := t.2.1 * α + β' * γ
        set M12 := t.2.1 * β + β' * δ
        set M21 := t.2.2 * α + δ' * γ
        set M22 := t.2.2 * β + δ' * δ
        have hMdet : M11 * M22 - M12 * M21 = 1 := by
          simp only [M11, M12, M21, M22]
          have : (t.2.1 * α + β' * γ) * (t.2.2 * β + δ' * δ) -
              (t.2.1 * β + β' * δ) * (t.2.2 * α + δ' * γ) =
              (t.2.1 * δ' - β' * t.2.2) * (α * δ - β * γ) := by ring
          rw [this, hdet', hdet, mul_one]
        have hMact : actForm t.1 M11 M12 M21 M22 = f := by
          simp only [f, ← hact', actForm_comp, M11, M12, M21, M22]
        obtain ⟨hf_eq, hunit⟩ := redForm_equiv_eq_and_unit hp hp3 hred_t hred hMdet hMact
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hunit with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
        · left
          have hx : t.2.1 = δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = -γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
        · right
          have hx : t.2.1 = -δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
      · intro ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ht1_mem
        · exact ht2_mem
    rw [hset_eq, Finset.card_pair ht1_ne_t2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 3b: Grouping by gcd and multiplicativity of quadratic root count -/

lemma repSet_card_eq_sum_primRepSet_card {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (repSet p n).card =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (primRepSet p (n / d ^ 2)).card := by
  have hmaps : ∀ t ∈ repSet p n, Int.gcd t.2.1 t.2.2 ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    intro t ht
    rw [mem_repSet_iff hp] at ht
    set d := Int.gcd t.2.1 t.2.2
    have hne : t.2.1 ≠ 0 ∨ t.2.2 ≠ 0 := by
      by_contra h
      have hx : t.2.1 = 0 := not_not.mp (not_or.mp h).1
      have hy : t.2.2 = 0 := not_not.mp (not_or.mp h).2
      have := ht.2; rw [hx, hy] at this; simp [evalForm] at this; omega
    have hd_pos : 0 < d := by
      rcases hne with hx | hy
      · exact Nat.pos_of_ne_zero fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      · exact Nat.pos_of_ne_zero fun h => hy (Int.gcd_eq_zero_iff.mp h).2
    have hdx0 : (d : ℤ) ∣ t.2.1 := Int.gcd_dvd_left t.2.1 t.2.2
    have hdy0 : (d : ℤ) ∣ t.2.2 := Int.gcd_dvd_right t.2.1 t.2.2
    obtain ⟨x', hx'⟩ := hdx0
    obtain ⟨y', hy'⟩ := hdy0
    have hev : (d : ℤ) ^ 2 * evalForm t.1 x' y' = (n : ℤ) := by
      have hscal : (d : ℤ) ^ 2 * evalForm t.1 x' y' = evalForm t.1 ((d : ℤ) * x') ((d : ℤ) * y') := by
        simp only [evalForm]; ring
      rw [hscal, ← hx', ← hy', ht.2]
    have hev_pos : 0 < evalForm t.1 x' y' := by
      have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hd_pos)
      nlinarith
    have hd2_dvd : d ^ 2 ∣ n := by
      refine ⟨(evalForm t.1 x' y').toNat, ?_⟩
      have hz : ((d ^ 2 * (evalForm t.1 x' y').toNat : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hev_pos.le]; exact hev
      exact_mod_cast hz.symm
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self d (by norm_num)) hd2_dvd, hn.ne'⟩, hd2_dvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨_, _⟩, hd2⟩
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0] at hd2; simp at hd2; omega
  refine Finset.card_bij (fun t _ => (t.1, (t.2.1 / (d : ℤ), t.2.2 / (d : ℤ)))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp]
    have hdx : (d : ℤ) ∣ t.2.1 := hgcd ▸ Int.gcd_dvd_left t.2.1 t.2.2
    have hdy : (d : ℤ) ∣ t.2.2 := hgcd ▸ Int.gcd_dvd_right t.2.1 t.2.2
    have hmul_x : (d : ℤ) * (t.2.1 / (d : ℤ)) = t.2.1 := Int.mul_ediv_cancel' hdx
    have hmul_y : (d : ℤ) * (t.2.2 / (d : ℤ)) = t.2.2 := Int.mul_ediv_cancel' hdy
    have hev' : evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = ((n / d ^ 2 : ℕ) : ℤ) := by
      have h1 : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = (n : ℤ) := by
        have hscal : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) =
            evalForm t.1 ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) := by
          simp only [evalForm]; ring
        rw [hscal, hmul_x, hmul_y, hev]
      have h2 : (d : ℤ) ^ 2 * ((n / d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd2
      have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hd_pos.ne')
      exact mul_left_cancel₀ hd2_ne (h1.trans h2.symm)
    have hgcd' : Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = 1 := by
      have h1 : Int.gcd ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) =
          d * Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) := by
        rw [Int.gcd_mul_left]; simp
      rw [hmul_x, hmul_y, hgcd] at h1
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
    exact ⟨⟨hf, hev'⟩, hgcd'⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter] at ht₁ ht₂
    have hdx1 : (d : ℤ) ∣ t₁.2.1 := ht₁.2 ▸ Int.gcd_dvd_left _ _
    have hdy1 : (d : ℤ) ∣ t₁.2.2 := ht₁.2 ▸ Int.gcd_dvd_right _ _
    have hdx2 : (d : ℤ) ∣ t₂.2.1 := ht₂.2 ▸ Int.gcd_dvd_left _ _
    have hdy2 : (d : ℤ) ∣ t₂.2.2 := ht₂.2 ▸ Int.gcd_dvd_right _ _
    have hf_eq : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
    have hxy_eq := Prod.mk.inj (Prod.mk.inj heq).2
    have hx_eq : t₁.2.1 / (d : ℤ) = t₂.2.1 / (d : ℤ) := hxy_eq.1
    have hy_eq : t₁.2.2 / (d : ℤ) = t₂.2.2 / (d : ℤ) := hxy_eq.2
    have hx : t₁.2.1 = t₂.2.1 := by
      rw [← Int.mul_ediv_cancel' hdx1, ← Int.mul_ediv_cancel' hdx2, hx_eq]
    have hy : t₁.2.2 = t₂.2.2 := by
      rw [← Int.mul_ediv_cancel' hdy1, ← Int.mul_ediv_cancel' hdy2, hy_eq]
    exact Prod.ext hf_eq (Prod.ext hx hy)
  · intro u hu
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp] at hu
    rcases hu with ⟨⟨hf, hev⟩, hgcd⟩
    refine ⟨(u.1, ((d : ℤ) * u.2.1, (d : ℤ) * u.2.2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_repSet_iff hp]
      have hev' : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = (n : ℤ) := by
        have hscal : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) =
            (d : ℤ) ^ 2 * evalForm u.1 u.2.1 u.2.2 := by simp only [evalForm]; ring
        rw [hscal, hev]
        exact_mod_cast Nat.mul_div_cancel' hd2
      have hgcd' : Int.gcd ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = d := by
        rw [Int.gcd_mul_left, hgcd]; simp
      exact ⟨⟨hf, hev'⟩, hgcd'⟩
    · have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      simp [Int.mul_ediv_cancel_left _ hd_ne]

/-- Solutions `b ∈ ZMod m` to `b^2 = -p`. -/
def quadRootZMod (p m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun b : ZMod m => b ^ 2 = -(p : ZMod m)

lemma two_mul_quadRootSet_card (p m : ℕ) (hm : 0 < m) :
    haveI : NeZero (4 * m) := ⟨by omega⟩
    2 * (quadRootSet p m).card = (quadRootZMod p (4 * m)).card := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hmaps : ∀ x ∈ quadRootZMod p (4 * m), x.val % (2 * m) ∈ quadRootSet p m := by
    intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hx_dvd : 4 * m ∣ x.val ^ 2 + p := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      rw [ZMod.natCast_zmod_val, hx, neg_add_cancel]
    have hdiff : x.val = x.val % (2 * m) + (2 * m) * (x.val / (2 * m)) :=
      (Nat.mod_add_div x.val (2 * m)).symm
    set r := x.val % (2 * m)
    set q := x.val / (2 * m)
    have hsq : x.val ^ 2 + p = (r ^ 2 + p) + 4 * m * (r * q + m * q ^ 2) := by
      rw [hdiff]; ring
    rw [hsq] at hx_dvd
    exact (Nat.dvd_add_left ⟨r * q + m * q ^ 2, rfl⟩).mp hx_dvd
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ quadRootSet p m,
      ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range] at hb
    rcases hb with ⟨hb_lt, hdvd⟩
    set x₁ : ZMod (4 * m) := (b : ZMod (4 * m))
    set x₂ : ZMod (4 * m) := ((b + 2 * m : ℕ) : ZMod (4 * m))
    have hx1_val : x₁.val = b := by
      simp only [x₁, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hx2_val : x₂.val = b + 2 * m := by
      simp only [x₂, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hne : x₁ ≠ x₂ := by
      intro h; have := congrArg ZMod.val h; rw [hx1_val, hx2_val] at this; omega
    have hx1_sq : x₁ ^ 2 = -(p : ZMod (4 * m)) := by
      have h0 : ((b ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h1 : x₁ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₁] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have hx2_sq : x₂ ^ 2 = -(p : ZMod (4 * m)) := by
      have hdvd2 : 4 * m ∣ (b + 2 * m) ^ 2 + p := by
        have : (b + 2 * m) ^ 2 + p = (b ^ 2 + p) + 4 * m * (b + m) := by ring
        rw [this]; exact dvd_add hdvd ⟨b + m, rfl⟩
      have h0 : (((b + 2 * m) ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      have h1 : x₂ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₂] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have heq : ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b} : Finset _) = {x₁, x₂} := by
      ext x
      simp only [Finset.mem_filter, quadRootZMod, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmod⟩
        have hlt : x.val < 4 * m := x.val_lt
        have hq_lt : x.val / (2 * m) < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdiv := Nat.mod_add_div x.val (2 * m)
        rw [hmod] at hdiv
        have hq : x.val / (2 * m) = 0 ∨ x.val / (2 * m) = 1 := by
          generalize hqv : x.val / (2 * m) = qv at hq_lt ⊢; omega
        rcases hq with hq0 | hq1
        · left; apply ZMod.val_injective; rw [hq0, mul_zero, add_zero] at hdiv; rw [hx1_val, hdiv]
        · right; apply ZMod.val_injective; rw [hq1, mul_one] at hdiv; rw [hx2_val, hdiv]
      · rintro (rfl | rfl)
        · exact ⟨hx1_sq, by rw [hx1_val]; exact Nat.mod_eq_of_lt hb_lt⟩
        · exact ⟨hx2_sq, by rw [hx2_val, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hb_lt⟩
    rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma quadRootZMod_mul (p : ℕ) {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂) :
    (quadRootZMod p (m₁ * m₂)).card = (quadRootZMod p m₁).card * (quadRootZMod p m₂).card := by
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    have hmap : e (x ^ 2) = e (-(p : ZMod (m₁ * m₂))) := congrArg e hx
    simp only [map_pow, map_neg, map_natCast] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy
    simp only [quadRootZMod, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    simp only [map_pow, map_neg, map_natCast, e.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

lemma quadRootZMod_four {p : ℕ} (h4 : p % 4 = 3) : (quadRootZMod p 4).card = 2 := by
  have hp4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, h4]; rfl
  have hneg : -(p : ZMod 4) = 1 := by rw [hp4]; decide
  have heq : quadRootZMod p 4 = {(1 : ZMod 4), (3 : ZMod 4)} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, hneg,
      Finset.mem_insert, Finset.mem_singleton]
    revert x; decide
  rw [heq]; decide

lemma quadRootSet_card_of_odd {p m : ℕ} [NeZero m] (h4 : p % 4 = 3) (hodd : Odd m) :
    (quadRootSet p m).card = (quadRootZMod p m).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcop : Nat.Coprime 4 m := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => by obtain ⟨k, hk⟩ := hodd; omega)).pow_left 2
  have h := two_mul_quadRootSet_card p m hm
  rw [quadRootZMod_mul p hcop, quadRootZMod_four h4] at h
  omega

lemma quadRootZMod_card_congr {p m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    (quadRootZMod p m₁).card = (quadRootZMod p m₂).card := by
  subst h; rfl

lemma quadRootSet_card_mul {p : ℕ} (h4 : p % 4 = 3) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime m₁ m₂) :
    (quadRootSet p (m₁ * m₂)).card = (quadRootSet p m₁).card * (quadRootSet p m₂).card := by
  have hodd_one : Odd m₁ ∨ Odd m₂ := by
    by_contra h
    have he1 : 2 ∣ m₁ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (not_or.mp h).1)
    have he2 : 2 ∣ m₂ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (not_or.mp h).2)
    have hd := Nat.dvd_gcd he1 he2
    rw [hcop.gcd_eq_one] at hd; omega
  have hstep : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → Odd b →
      (quadRootSet p (a * b)).card = (quadRootSet p a).card * (quadRootSet p b).card := by
    intro a b ha hb hcab hb_odd
    have : NeZero a := ⟨ha.ne'⟩
    have : NeZero b := ⟨hb.ne'⟩
    have : NeZero (4 * a) := ⟨by omega⟩
    have : NeZero (4 * (a * b)) := ⟨by positivity⟩
    have h4b : Nat.Coprime 4 b := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => by obtain ⟨k, hk⟩ := hb_odd; omega)).pow_left 2
    have h4ab : Nat.Coprime (4 * a) b := h4b.mul_left hcab
    have h1 := two_mul_quadRootSet_card p (a * b) (Nat.mul_pos ha hb)
    have h2 := two_mul_quadRootSet_card p a ha
    have h3 := quadRootSet_card_of_odd (p := p) h4 hb_odd
    have hcongr : (quadRootZMod p (4 * (a * b))).card = (quadRootZMod p ((4 * a) * b)).card :=
      quadRootZMod_card_congr (mul_assoc 4 a b).symm
    have hmul := quadRootZMod_mul p h4ab
    rw [hcongr, hmul, ← h2, ← h3] at h1
    nlinarith
  rcases hodd_one with ho1 | ho2
  · rw [mul_comm, hstep hm₂ hm₁ hcop.symm ho1, mul_comm]
  · exact hstep hm₁ hm₂ hcop ho2

lemma quadRootSet_card_one {p : ℕ} (h4 : p % 4 = 3) : (quadRootSet p 1).card = 1 := by
  have h := quadRootSet_card_of_odd (p := p) (m := 1) h4 odd_one
  rw [h]
  have heq : quadRootZMod p 1 = {0} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩
  rw [heq]; simp

lemma quadRootSet_card_two_pow {p k : ℕ} (h8 : p % 8 = 7) (hk : 1 ≤ k) :
    (quadRootSet p (2 ^ k)).card = 2 := DyadicRoots.quad_count h8 hk

lemma quadRootSet_card_p {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    (quadRootSet p p).card = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [quadRootSet_card_of_odd h4 (Nat.odd_iff.mpr (by omega))]
  have heq : quadRootZMod p p = {(0 : ZMod p)} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ZMod.natCast_self, neg_zero, sq_eq_zero_iff]
  rw [heq]; simp

lemma quadRootSet_card_p_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (quadRootSet p (p ^ k)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  simp only [quadRootSet, Finset.mem_filter] at hb
  have hp2 : p ^ 2 ∣ 4 * p ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨4 * p ^ j, ?_⟩; ring
  have hp2_sum : p ^ 2 ∣ b ^ 2 + p := dvd_trans hp2 hb.2
  have hp_sum : p ∣ b ^ 2 + p := dvd_trans (dvd_pow_self p (by norm_num)) hp2_sum
  have hp_b2 : p ∣ b ^ 2 := (Nat.dvd_add_left (dvd_refl p)).mp hp_sum
  have hp_b : p ∣ b := hp.dvd_of_dvd_pow hp_b2
  obtain ⟨r, rfl⟩ := hp_b
  have hp2_b2 : p ^ 2 ∣ (p * r) ^ 2 := ⟨r ^ 2, by ring⟩
  have hp2_p : p ^ 2 ∣ p := (Nat.dvd_add_right hp2_b2).mp hp2_sum
  have := Nat.le_of_dvd hp.pos hp2_p
  nlinarith [hp.two_le]

lemma quadRootZMod_prime_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    ((quadRootZMod p q).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hrec : legendreSym q (-(p : ℤ)) = legendreSym p q := by
    have hqr := legendreSym.quadratic_reciprocity hq2 hp2 hqp
    rw [show -(p : ℤ) = (-1) * (p : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2]
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h1 : (-1 : ℤ) ^ (q / 2 * (p / 2)) = (-1 : ℤ) ^ (q / 2) := by
      have hp_half : p / 2 % 2 = 1 := by omega
      rw [mul_comm, pow_mul]
      have : ((-1 : ℤ) ^ (p / 2)) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, hp_half, pow_one]
      rw [this]
    have h2 : ZMod.χ₄ q = (-1 : ℤ) ^ (q / 2) := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with hq1 | hq3
      · have hq2' : q / 2 % 2 = 0 := by omega
        simp [hq_odd, hq1, neg_one_pow_eq_pow_mod_two, hq2']
      · have hq2' : q / 2 % 2 = 1 := by omega
        simp [hq_odd, hq3, neg_one_pow_eq_pow_mod_two, hq2']
    have hqp_ne0 : ((p : ℤ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using h)
      rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
      · exact hq.ne_one h1
      · exact hqp h2
    have hsq : legendreSym q (p : ℤ) * legendreSym q (p : ℤ) = 1 := by
      rcases legendreSym.eq_one_or_neg_one q hqp_ne0 with h | h <;> rw [h] <;> norm_num
    calc
      ZMod.χ₄ q * legendreSym q (p : ℤ)
          = (-1 : ℤ) ^ (q / 2 * (p / 2)) * legendreSym q (p : ℤ) := by rw [h2, h1]
      _ = (legendreSym p (q : ℤ) * legendreSym q (p : ℤ)) * legendreSym q (p : ℤ) := by rw [← hqr]
      _ = legendreSym p (q : ℤ) * (legendreSym q (p : ℤ) * legendreSym q (p : ℤ)) := by ring
      _ = legendreSym p (q : ℤ) := by rw [hsq, mul_one]
  have hne0 : ((-(p : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using neg_eq_zero.mp (by simpa using h))
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
    · exact hq.ne_one h1
    · exact hqp h2
  rw [← hrec]
  rcases legendreSym.eq_one_or_neg_one q hne0 with h1 | hm1
  · rw [h1]
    obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff q hne0).mp h1
    have hu_sq : u ^ 2 = -(p : ZMod q) := by simpa [sq] using hu.symm
    have hu_ne0 : u ≠ 0 := fun h => hne0 (by rw [hu, h, mul_zero])
    have hu_ne_neg : u ≠ -u := by
      intro h
      have h2u : (2 : ZMod q) * u = 0 := by linear_combination h
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h2z
        have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
        exact hq2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hq.two_le)
      exact hu_ne0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
    have heq : quadRootZMod p q = {u, -u} := by
      ext x
      simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hfac : (x - u) * (x + u) = 0 := by linear_combination hx - hu_sq
        rcases mul_eq_zero.mp hfac with hs | ha
        · left; exact sub_eq_zero.mp hs
        · right; exact eq_neg_of_add_eq_zero_left ha
      · rintro (rfl | rfl)
        · exact hu_sq
        · rw [neg_sq]; exact hu_sq
    rw [heq, Finset.card_pair hu_ne_neg]; norm_num
  · rw [hm1]
    have hempty : quadRootZMod p q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hsq : IsSquare ((-(p : ℤ) : ℤ) : ZMod q) := ⟨x, by simpa [sq] using hx.symm⟩
      have := (legendreSym.eq_one_iff q hne0).mpr hsq
      omega
    rw [hempty]; simp

lemma quadRootZMod_prime_pow_hensel {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
    haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
    (quadRootZMod p (q ^ (k + 1))).card = (quadRootZMod p (q ^ k)).card := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
  let proj : ZMod (q ^ (k + 1)) →+* ZMod (q ^ k) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k))
  have hmaps : ∀ x ∈ quadRootZMod p (q ^ (k + 1)), proj x ∈ quadRootZMod p (q ^ k) := by
    intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := congrArg proj hx
    simpa [map_pow, map_neg, map_natCast] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ quadRootZMod p (q ^ k),
      ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r}).card = 1 := by
    intro r hr
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    set r0 : ℕ := r.val
    have hr0_lt : r0 < q ^ k := r.val_lt
    have hr0_dvd : q ^ k ∣ r0 ^ 2 + p := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      rw [ZMod.natCast_zmod_val, hr, neg_add_cancel]
    set s : ℕ := (r0 ^ 2 + p) / q ^ k
    have hs_eq : r0 ^ 2 + p = q ^ k * s := (Nat.mul_div_cancel' hr0_dvd).symm
    have h2r0_ne : ((2 * r0 : ℕ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff (2 * r0) q).mp h
      rcases hq.dvd_mul.mp hd with h2 | hr0
      · exact hq2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h2) hq.two_le)
      · have hq_sum : q ∣ r0 ^ 2 + p := dvd_trans (dvd_pow_self q (by omega)) hr0_dvd
        have hq_r2 : q ∣ r0 ^ 2 := dvd_trans hr0 (dvd_pow_self r0 (by norm_num))
        have hq_p : q ∣ p := (Nat.dvd_add_right hq_r2).mp hq_sum
        rcases hp.eq_one_or_self_of_dvd q hq_p with h1 | h2
        · exact hq.ne_one h1
        · exact hqp h2
    set tZ : ZMod q := -(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹
    set t0 : ℕ := tZ.val
    have ht0_lt : t0 < q := tZ.val_lt
    set lift0 : ZMod (q ^ (k + 1)) := ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ (k + 1)))
    have hcond : ∀ t : ℕ, t < q →
        (q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p ↔ t = t0) := by
      intro t ht
      have hexp : (r0 + t * q ^ k) ^ 2 + p =
          q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by
        have h2k : q ^ (2 * k) = q ^ (k + 1) * q ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (r0 + t * q ^ k) ^ 2 + p = (r0 ^ 2 + p) + 2 * r0 * t * q ^ k + t ^ 2 * (q ^ k) ^ 2 := by ring
          _ = q ^ k * s + 2 * r0 * t * q ^ k + t ^ 2 * q ^ (2 * k) := by rw [hs_eq, ← pow_mul, mul_comm k 2]
          _ = q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by rw [h2k]; ring
      rw [hexp, Nat.dvd_add_left ⟨t ^ 2 * q ^ (k - 1), rfl⟩,
        pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k), ← ZMod.natCast_eq_zero_iff]
      push_cast
      constructor
      · intro h
        have ht_eq : (t : ZMod q) = tZ := by
          have hmul : ((2 * r0 : ℕ) : ZMod q) * (t : ZMod q) = -(s : ZMod q) := by
            push_cast; linear_combination h
          have := congrArg (· * ((2 * r0 : ℕ) : ZMod q)⁻¹) hmul
          simp only [tZ]
          rw [mul_comm (((2 * r0 : ℕ) : ZMod q)), mul_assoc, mul_inv_cancel₀ h2r0_ne, mul_one] at this
          exact this
        have hval : (t : ZMod q).val = tZ.val := congrArg ZMod.val ht_eq
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ht] at hval
      · rintro rfl
        have htz : (t0 : ZMod q) = tZ := ZMod.natCast_zmod_val tZ
        rw [htz]; simp only [tZ]
        have : (2 : ZMod q) * (r0 : ZMod q) = ((2 * r0 : ℕ) : ZMod q) := by push_cast; rfl
        rw [this]
        have hmul : ((2 * r0 : ℕ) : ZMod q) * (-(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹) = -(s : ZMod q) := by
          rw [mul_comm (-(s : ZMod q)), ← mul_assoc, mul_inv_cancel₀ h2r0_ne, one_mul]
        rw [hmul, add_neg_cancel]
    have hset : ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r} : Finset _) = {lift0} := by
      ext x
      simp only [Finset.mem_filter, quadRootZMod, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx_sq, hx_proj⟩
        have hx_lt : x.val < q ^ k * q := by simpa [pow_succ] using x.val_lt
        have hx_mod : x.val % q ^ k = r0 := by
          have h1 : proj (x.val : ZMod (q ^ (k + 1))) = r := by rwa [ZMod.natCast_zmod_val]
          have h2 : (x.val : ZMod (q ^ k)) = r := by simpa [proj] using h1
          have h3 := congrArg ZMod.val h2
          rwa [ZMod.val_natCast] at h3
        set t : ℕ := x.val / q ^ k
        have ht_lt : t < q := Nat.div_lt_of_lt_mul (by linarith)
        have hx_eq : x.val = r0 + t * q ^ k := by
          have := Nat.mod_add_div x.val (q ^ k); rw [hx_mod, mul_comm] at this; exact this.symm
        have hdvd : q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p := by
          rw [← hx_eq, ← ZMod.natCast_eq_zero_iff]; push_cast
          rw [ZMod.natCast_zmod_val, hx_sq, neg_add_cancel]
        have ht_eq : t = t0 := (hcond t ht_lt).mp hdvd
        apply ZMod.val_injective
        rw [hx_eq, ht_eq]
        simp only [lift0, ZMod.val_natCast]
        have hlt_lift : r0 + t0 * q ^ k < q ^ (k + 1) := by
          rw [pow_succ]
          have : (t0 + 1) * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ ht0_lt
          nlinarith
        exact (Nat.mod_eq_of_lt hlt_lift).symm
      · rintro rfl
        refine ⟨?_, ?_⟩
        · have hdvd := (hcond t0 ht0_lt).mpr rfl
          have h0 : (((r0 + t0 * q ^ k) ^ 2 + p : ℕ) : ZMod (q ^ (k + 1))) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          have h1 : lift0 ^ 2 + (p : ZMod (q ^ (k + 1))) = 0 := by simpa [lift0] using h0
          exact eq_neg_of_add_eq_zero_left h1
        · have hproj_nat : proj lift0 = ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ k)) := by
            simp only [lift0, map_natCast]
          rw [hproj_nat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          exact ZMod.natCast_zmod_val r
    rw [hset]; simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_one]

lemma quadRootSet_card_odd_prime_pow {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    ((quadRootSet p (q ^ k)).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have hodd : Odd (q ^ k) := Odd.pow (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2))
  rw [quadRootSet_card_of_odd h4 hodd]
  have hind : ∀ j : ℕ, ∀ [NeZero (q ^ (j + 1))],
      ((quadRootZMod p (q ^ (j + 1))).card : ℤ) = 1 + legendreSym p q := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [quadRootZMod_card_congr (pow_one q)]
      exact quadRootZMod_prime_odd (p := p) (q := q) h4 hq2 hqp
    | succ j ih =>
      intro _
      have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      rw [quadRootZMod_prime_pow_hensel hp hq hq2 hqp (by omega : 1 ≤ j + 1)]
      exact ih
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  rw [quadRootZMod_card_congr (show q ^ (1 + j) = q ^ (j + 1) by rw [add_comm])]
  exact hind j

lemma legendreSym_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    legendreSym p (a ^ k) = (legendreSym p a) ^ k := by
  induction k with
  | zero => simp [legendreSym.at_one]
  | succ k ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]

lemma sum_neg_one_pow_range (e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_one]
      simp [hk, hk1, hpow]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_zero]
      simp [hk, hk1, hpow]

lemma nat_gcd_mul_of_coprime (d a b : ℕ) (hcop : Nat.Coprime a b) :
    Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hcg : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  apply Nat.dvd_antisymm
  · have ha : Nat.gcd d (a * b) ∣ Nat.gcd (d * b) (a * b) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) b) (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_mul_right] at ha
    have hd1 : Nat.gcd d a ∣ Nat.gcd d (a * b) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left d a) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) b)
    have hda_pos : 0 < Nat.gcd d a := Nat.pos_of_ne_zero fun h => hd0 (Nat.gcd_eq_zero_iff.mp h).1
    have hda : Nat.gcd d (a * b) / Nat.gcd d a ∣ b :=
      (Nat.mul_dvd_mul_iff_left hda_pos).mp (by rwa [Nat.mul_div_cancel' hd1])
    have hdb : Nat.gcd d (a * b) / Nat.gcd d a ∣ Nat.gcd d b :=
      Nat.dvd_gcd (dvd_trans (Nat.div_dvd_of_dvd hd1) (Nat.gcd_dvd_left _ _)) hda
    rw [← Nat.mul_div_cancel' hd1]
    exact Nat.mul_dvd_mul_left _ hdb
  · exact hcg.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) b))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) a))

/-- Final Part 3 theorem: `R(n) = 2 * ∑_{d | n} legendreSym p d` for all `n ≥ 1`. -/
theorem repSet_card_eq_two_mul_sum_legendre {p n : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (h8 : p % 8 = 7) (hn : 0 < n) :
    ((repSet p n).card : ℤ) = 2 * ∑ d ∈ n.divisors, legendreSym p d := by
  have hp : p.Prime := Fact.out
  have h4 : p % 4 = 3 := by omega
  set F : ℕ → ℤ := fun m =>
    ∑ d ∈ m.divisors.filter (fun d => d ^ 2 ∣ m), ((quadRootSet p (m / d ^ 2)).card : ℤ)
  set G : ℕ → ℤ := fun m => ∑ d ∈ m.divisors, legendreSym p d
  have hLHS : ((repSet p n).card : ℤ) = 2 * F n := by
    rw [repSet_card_eq_sum_primRepSet_card hp hn]
    simp only [F, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0] at hd; simp at hd
    have hq_pos : 0 < n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hd.2) (pow_pos hd_pos 2)
    rw [primRepSet_card_eq_two_mul_quadRootSet_card hp hp3 hq_pos]
    push_cast; rfl
  rw [hLHS]; congr 1
  have hF_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    dsimp only [F]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy ⊢
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      exact ⟨⟨mul_dvd_mul h1 h2, (Nat.mul_pos ha hb).ne'⟩, by rw [mul_pow]; exact mul_dvd_mul h1sq h2sq⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy₁ hxy₂
      have hc1 : Nat.Coprime xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1.1 |>.coprime_dvd_right hxy₂.2.1.1
      have hc2 : Nat.Coprime xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1.1 |>.coprime_dvd_right hxy₁.2.1.1
      have hd1 : xy₁.1 ∣ xy₂.1 := hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
      have hd2 : xy₂.1 ∣ xy₁.1 := hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
      have h1 : xy₁.1 = xy₂.1 := Nat.dvd_antisymm hd1 hd2
      have hpos1 : 0 < xy₁.1 := Nat.pos_of_dvd_of_pos hxy₁.1.1.1 ha
      have h2 : xy₁.2 = xy₂.2 := Nat.eq_of_mul_eq_mul_left hpos1 (h1 ▸ heq)
      exact Prod.ext h1 h2
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      set d₁ := Nat.gcd d a
      set d₂ := Nat.gcd d b
      have hd_eq : d = d₁ * d₂ := by
        have := nat_gcd_mul_of_coprime d a b hcop
        rw [Nat.gcd_eq_left hd.1.1] at this; exact this
      have hd1_sq : d₁ ^ 2 ∣ a := by
        have h1 : d₁ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d a) 2) hd.2
        have hc : Nat.Coprime (d₁ ^ 2) b := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).pow_left 2
        exact hc.dvd_of_dvd_mul_right h1
      have hd2_sq : d₂ ^ 2 ∣ b := by
        have h2 : d₂ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d b) 2) hd.2
        have hc : Nat.Coprime (d₂ ^ 2) a := (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d b)).pow_left 2
        exact hc.dvd_of_dvd_mul_left h2
      refine ⟨(d₁, d₂), ?_, hd_eq.symm⟩
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, hd1_sq⟩, ⟨⟨Nat.gcd_dvd_right d b, hb.ne'⟩, hd2_sq⟩⟩
    · intro xy hxy
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      have hdiv_eq : a * b / (xy.1 * xy.2) ^ 2 = (a / xy.1 ^ 2) * (b / xy.2 ^ 2) := by
        rw [mul_pow]
        have h1pos : 0 < xy.1 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos h1 ha) 2
        have h2pos : 0 < xy.2 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos h2 hb) 2
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h1pos h2pos) (by
          rw [Nat.mul_div_cancel' (mul_dvd_mul h1sq h2sq)]
          calc
            a * b = (xy.1 ^ 2 * (a / xy.1 ^ 2)) * (xy.2 ^ 2 * (b / xy.2 ^ 2)) := by
              rw [Nat.mul_div_cancel' h1sq, Nat.mul_div_cancel' h2sq]
            _ = xy.1 ^ 2 * xy.2 ^ 2 * (a / xy.1 ^ 2 * (b / xy.2 ^ 2)) := by ring)
      have hqa : 0 < a / xy.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd ha h1sq) (pow_pos (Nat.pos_of_dvd_of_pos h1 ha) 2)
      have hqb : 0 < b / xy.2 ^ 2 := Nat.div_pos (Nat.le_of_dvd hb h2sq) (pow_pos (Nat.pos_of_dvd_of_pos h2 hb) 2)
      have hqcop : Nat.Coprime (a / xy.1 ^ 2) (b / xy.2 ^ 2) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1sq) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2sq)
      rw [hdiv_eq, quadRootSet_card_mul h4 hqa hqb hqcop]; push_cast; rfl
  have hG_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
      exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, (Nat.mul_pos ha hb).ne'⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy₁ hxy₂
      have hc1 : Nat.Coprime xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1 |>.coprime_dvd_right hxy₂.2.1
      have hc2 : Nat.Coprime xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1 |>.coprime_dvd_right hxy₁.2.1
      have h1 : xy₁.1 = xy₂.1 := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩)
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hxy₁.1.1 ha) (h1 ▸ heq))
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
      · have := nat_gcd_mul_of_coprime d a b hcop
        rw [Nat.gcd_eq_left hd.1] at this; exact this.symm
    · intro xy _
      rw [Nat.cast_mul, legendreSym.mul]
  have hFG_pp : ∀ (q e : ℕ), q.Prime → F (q ^ e) = G (q ^ e) := by
    intro q e hq
    haveI : Fact q.Prime := ⟨hq⟩
    have hG_val : G (q ^ e) = ∑ i ∈ Finset.range (e + 1), (legendreSym p q) ^ i := by
      simp only [G, Nat.divisors_prime_pow hq, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, legendreSym_pow]
    have hF_val : F (q ^ e) = ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) := by
      simp only [F]
      refine (Finset.sum_bij (fun j _ => q ^ j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_range, Finset.mem_filter, Nat.mem_divisors] at hj ⊢
        refine ⟨⟨pow_dvd_pow q (by omega), (pow_pos hq.pos e).ne'⟩, ?_⟩
        rw [← pow_mul, mul_comm]; exact pow_dvd_pow q (by omega)
      · intro j₁ _ j₂ _ heq
        exact Nat.pow_right_injective hq.two_le heq
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd.1.1
        have h2j : 2 * j ≤ e := by
          have hd2 : q ^ (2 * j) ∣ q ^ e := by
            have := hd.2; rw [← pow_mul, mul_comm] at this; exact this
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hd2
        exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hdiv : q ^ e / (q ^ j) ^ 2 = q ^ (e - 2 * j) := by
          rw [← pow_mul, mul_comm j 2]; exact Nat.pow_div (by omega) hq.pos
        rw [hdiv]
    rw [hF_val, hG_val]
    have split_count (count : ∀ k : ℕ, 0 < k → ((quadRootSet p (q ^ k)).card : ℤ) = 2) :
        (∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ)) =
          (e + 1 : ℤ) := by
      have rest (m : ℕ) (hm : ∀ j < m, 0 < e - 2 * j) :
          (∑ j ∈ Finset.range m, ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ)) = (m : ℤ) * 2 := by
        calc
          _ = ∑ _j ∈ Finset.range m, (2 : ℤ) := by
            exact Finset.sum_congr rfl fun j hj => count _ (hm _ (Finset.mem_range.mp hj))
          _ = _ := by simp [nsmul_eq_mul]
      by_cases hev : e % 2 = 0
      · rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
          show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4,
          rest _ (by omega)]
        omega
      · rw [rest _ (by omega)]
        omega
    by_cases hq2 : q = 2
    · subst q
      have h2 : legendreSym p ((2 : ℕ) : ℤ) = 1 := ClassSeven.legendre_two_of_mod8 p h8
      rw [h2, split_count (fun k hk => by exact_mod_cast quadRootSet_card_two_pow h8 hk)]
      simp
    · by_cases hqp : q = p
      · rcases hqp with rfl
        have hlegp : legendreSym q (q : ℤ) = 0 := by rw [legendreSym.eq_zero_iff]; simp
        rw [hlegp]
        have hRHS' : ∑ i ∈ Finset.range (e + 1), (0 : ℤ) ^ i = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [zero_pow hi]
          · intro h; simp at h
        have hLHS' : ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet q (q ^ (e - 2 * j))).card : ℤ) = 1 := by
          rw [Finset.sum_eq_single (e / 2)]
          · by_cases hev : e % 2 = 0
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · rw [show e - 2 * (e / 2) = 1 by omega, pow_one, quadRootSet_card_p hq h4]; simp
          · intro j hj hne
            simp only [Finset.mem_range] at hj
            rw [quadRootSet_card_p_pow hq (by omega)]; simp
          · intro h; simp at h
        rw [hLHS', hRHS']
      · have hq_ne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
          intro h
          have hd := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using h)
          rcases hq.eq_one_or_self_of_dvd p hd with h1 | h2
          · exact hp.ne_one h1
          · exact hqp h2.symm
        rcases legendreSym.eq_one_or_neg_one p hq_ne0 with h1 | hm1
        · rw [h1, split_count (fun k hk => by rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp hk, h1]; norm_num)]
          simp
        · rw [hm1, sum_neg_one_pow_range]
          split_ifs with hev
          · rw [Finset.sum_eq_single (e / 2)]
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · intro j hj hne
              simp only [Finset.mem_range] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
            · intro h; simp at h
          · refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_range] at hj
            rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
  clear hLHS
  have hmain : ∀ k : ℕ, 0 < k → F k = G k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1; simpa using hFG_pp 2 0 Nat.prime_two
      · set q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk1
        set e := k.factorization q
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hk.ne' (Nat.minFac_dvd k)
        have hqe_dvd : q ^ e ∣ k := Nat.ordProj_dvd k q
        set m := k / q ^ e
        have hkm : k = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk hqe_dvd) (pow_pos hq.pos e)
        have hcop : Nat.Coprime (q ^ e) m := by
          refine Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr fun hqm => ?_)
          have hqe1 : q ^ (e + 1) ∣ k := by
            obtain ⟨r, hr⟩ := hqm; refine ⟨r, ?_⟩; rw [hkm, hr, pow_succ]; ring
          have hle := (hq.pow_dvd_iff_le_factorization hk.ne').mp hqe1
          omega
        have hm_lt : m < k := by
          have hqe_gt : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
          nlinarith
        rw [hkm, hF_mul (pow_pos hq.pos e) hm_pos hcop, hG_mul (pow_pos hq.pos e) hm_pos hcop,
          hFG_pp q e hq, ih m hm_lt hm_pos]
  exact hmain n hn

end ClassSevenForms

open scoped Real BigOperators
open Filter Topology

namespace ClassSevenEllipse

/-! ### Step 4A: Hyperbola asymptotic for ∑_{n=1}^X R(n) / X → 2 * L(1, χ) -/

lemma floor_div_approx (X d : ℕ) (hd : 0 < d) :
    |(((X / d : ℕ) : ℝ)) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (X / d : ℕ) * d ≤ X := Nat.div_mul_le_self X d
  have h2 : X < ((X / d : ℕ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := X) hd
    linarith
  have h1R : ((X / d : ℕ) : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
  have h2R : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h2
  have hle1 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr h1R
  have hlt2 : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2R
  rw [abs_le]
  constructor <;> linarith

lemma sum_Icc_sum_divisors_eq (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f d =
      ∑ d ∈ Finset.Icc 1 X, f d * ((X / d : ℕ) : ℝ) := by
  calc
    ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f d
        = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ n then f d else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hdn, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn.1, le_trans (Nat.le_of_dvd hn.1 hdn) hn.2⟩, hdn⟩
          · rintro ⟨_, hdn⟩
            exact ⟨hdn, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, if d ∣ n then f d else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 X, f d * ((X / d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : (Finset.filter (fun n => d ∣ n) (Finset.Icc 1 X)).card = X / d := by
            have hIcc : (Finset.Icc 1 (X / d)).card = X / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
            rw [← hIcc]
            refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd.1, Nat.div_le_div_right hn.1.2⟩
            · intro n₁ hn₁ n₂ hn₂ heq
              simp only [Finset.mem_filter] at hn₁ hn₂
              rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
            · intro k hk
              simp only [Finset.mem_Icc] at hk
              refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd.1⟩
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨by nlinarith [hd.1, hk.1],
                le_trans (Nat.mul_le_mul_left d hk.2) (Nat.mul_div_le X d)⟩, dvd_mul_right d k⟩
          rw [hcard]

lemma tendsto_hyperbola_sum {p : ℕ} [Fact p.Prime]
    (LVal : ℝ)
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ) / (n : ℝ)) atTop (𝓝 LVal))
    (habel : ∀ {M N : ℕ} {f : ℕ → ℝ}, M < N →
      (∀ n, M + 1 ≤ n → n ≤ N → 0 ≤ f n) →
      (∀ n, M + 1 ≤ n → n + 1 ≤ N → f (n + 1) ≤ f n) →
      |∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1)) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 X, (2 : ℝ) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ)) / (X : ℝ))
      atTop (𝓝 (2 * LVal)) := by
  have hsqrt_tendsto : Tendsto (fun X : ℕ => Nat.sqrt X) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  have hL_sqrt : Tendsto (fun X : ℕ =>
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 LVal) :=
    hL.comp hsqrt_tendsto
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ X : ℕ, 1 ≤ X →
        |(∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)| ≤
        (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ) := by
      intro X hX
      set M := Nat.sqrt X
      have hMX : M ≤ X := Nat.sqrt_le_self X
      have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg X), sq]
        exact_mod_cast Nat.sqrt_le X
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
      have hsplit : ∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) =
          (∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) := by
        have hunion : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro d hd1 hd2; simp only [Finset.mem_Icc] at hd1 hd2; omega
      have hhead : |∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
          (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)| ≤ (M : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          |∑ d ∈ Finset.Icc 1 M, ((legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
              (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)))|
              ≤ ∑ d ∈ Finset.Icc 1 M, |(legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              simp only [Finset.mem_Icc] at hd
              have hfac : (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)) =
                  (legendreSym p d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) := by ring
              rw [hfac, abs_mul]
              have hleg : |(legendreSym p d : ℝ)| ≤ 1 := by
                by_cases h0 : ((d : ℤ) : ZMod p) = 0
                · rw [(legendreSym.eq_zero_iff p d).mpr h0]; norm_num
                · rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> rw [h] <;> norm_num
              have hfl := floor_div_approx X d hd.1
              nlinarith [abs_nonneg (legendreSym p d : ℝ), abs_nonneg (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))]
          _ = (M : ℝ) := by simp
      have htail : |∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)| ≤
          2 * (p : ℝ) * Real.sqrt (X : ℝ) := by
        by_cases hlt : M < X
        · have hb := habel hlt (f := fun d => ((X / d : ℕ) : ℝ))
            (fun d _ _ => Nat.cast_nonneg _)
            (fun d _ _ => Nat.cast_le.mpr (Nat.div_le_div_left (by omega) (by omega)))
          have hdiv_le : ((X / (M + 1) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
            have hM1 : Real.sqrt (X : ℝ) < (M + 1 : ℝ) := by
              rw [Real.sqrt_lt' (by positivity), sq]
              have := Nat.lt_succ_sqrt X
              exact_mod_cast this
            have hle1 : ((X / (M + 1) : ℕ) : ℝ) ≤ (X : ℝ) / (M + 1 : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (M + 1)
            have hle2 : (X : ℝ) / (M + 1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              calc
                (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
                _ ≤ Real.sqrt (X : ℝ) * (M + 1 : ℝ) := by nlinarith
            exact le_trans hle1 hle2
          have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
          exact le_trans hb (mul_le_mul_of_nonneg_left hdiv_le hp_nn)
        · have hempty : Finset.Icc (M + 1) X = ∅ := by
            rw [Finset.Icc_eq_empty_iff]; omega
          rw [hempty, Finset.sum_empty, abs_zero]
          positivity
      have hrew : (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ) =
          ((∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))) / (X : ℝ) := by
        rw [hsplit]; field_simp [hX_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hX_pos]
      calc
        |(∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))| / (X : ℝ)
            ≤ (|∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)| +
              |∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)|) / (X : ℝ) := by
              gcongr; exact abs_add_le _ _
        _ ≤ ((M : ℝ) + 2 * (p : ℝ) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ ≤ (Real.sqrt (X : ℝ) + 2 * (p : ℝ) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ = (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ) := by
            rw [div_eq_div_iff hX_pos.ne' hsqrt_pos.ne']
            have hXeq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg X)
            linear_combination (2 * (p : ℝ) + 1) * hXeq
    have hrhs : Tendsto (fun X : ℕ => (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := 2 * (p : ℝ) + 1)).div_atTop hsq
    refine squeeze_zero_norm' (a := fun X : ℕ => (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ)) ?_ hrhs
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact hbound X hX
  have hsum_tendsto : Tendsto (fun X : ℕ =>
      (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ))
      atTop (𝓝 LVal) := by
    have := hdiff_zero.add hL_sqrt
    simpa [sub_add_cancel] using this
  have h2 := hsum_tendsto.const_mul (2 : ℝ)
  refine h2.congr fun X => ?_
  rw [← Finset.mul_sum, sum_Icc_sum_divisors_eq, mul_div_assoc]

/-! ### Step 4B: 1D Riemann sum on ellipses → 2π / √p per reduced form -/

lemma card_int_Icc_real_approx {u v : ℝ} (huv : u ≤ v) :
    |((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) - (v - u)| ≤ 1 := by
  by_cases hle : ⌈u⌉ ≤ ⌊v⌋
  · have hcard : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) = (⌊v⌋ : ℝ) - (⌈u⌉ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉ := by omega
      have hz : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) = ⌊v⌋ + 1 - ⌈u⌉ := Int.toNat_of_nonneg hnn
      have hr : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℕ) : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by
        exact_mod_cast hz
      rw [hr]; push_cast; ring
    rw [hcard]
    have h1 : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
    have h2 : v - 1 < (⌊v⌋ : ℝ) := by linarith [Int.lt_floor_add_one v]
    have h3 : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
    have h4 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    rw [abs_le]; constructor <;> linarith
  · have hlt : ⌊v⌋ < ⌈u⌉ := not_le.mp hle
    have hempty : Finset.Icc ⌈u⌉ ⌊v⌋ = ∅ := Finset.Icc_eq_empty_of_lt hlt
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr huv)]
    have h1 : (⌊v⌋ : ℝ) + 1 ≤ (⌈u⌉ : ℝ) := by exact_mod_cast hlt
    have h2 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
    have h3 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    linarith

lemma integral_sqrt_one_sub_sq_zero_one :
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = π / 4 := by
  have hfull : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) = π / 2 := integral_sqrt_one_sub_sq
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have heven : ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) = ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.sqrt (1 - t ^ 2)) (a := 0) (b := 1)
    simpa [neg_sq] using this.symm
  linarith

lemma riemann_sqrt_one_sub_sq_approx {R : ℝ} (hR : 1 ≤ R) :
    |(1 / R) * ∑ y ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ),
        Real.sqrt (1 - ((y : ℝ) / R) ^ 2) - π / 2| ≤ 1 / R := by
  set Y : ℕ := ⌊R⌋₊
  set g : ℝ → ℝ := fun t => Real.sqrt (1 - t ^ 2)
  have hR_pos : 0 < R := by linarith
  have hcont : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hg_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    apply Real.sqrt_le_sqrt
    nlinarith
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => Real.sqrt_nonneg _
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt : R < (Y + 1 : ℝ) := Nat.lt_floor_add_one R
  -- Step 1: Lower bound π / 4 ≤ (1 / R) * ∑_{k=0}^Y g(k / R)
  have hlower : π / 4 ≤ (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := by
    have hstep : ∀ k ∈ Finset.range (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t ≤ (1 / R) * g ((k : ℝ) / R) := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R), g t ≤ g ((k : ℝ) / R) := by
        intro t ht
        exact hg_anti (div_nonneg (Nat.cast_nonneg k) hR_pos.le) ht.1
      calc
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t
            ≤ ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g ((k : ℝ) / R) := by
              refine intervalIntegral.integral_mono_on hab
                (hcont.intervalIntegrable _ _) intervalIntegrable_const hbd
        _ = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g ((k : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / R) * g ((k : ℝ) / R) := by push_cast; ring
    have hsum_int : ∑ k ∈ Finset.range (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / R) (n := Y + 1)
        (fun k _ => hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      simpa using htel
    have hge_int : π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have h1le : (1 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / R := by
        rw [one_le_div hR_pos]; exact_mod_cast hR_lt.le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 1 (((Y + 1 : ℕ) : ℝ) / R))
      have htail_nn : 0 ≤ ∫ t in (1 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t :=
        intervalIntegral.integral_nonneg h1le fun t _ => hg_nn t
      linarith
    calc
      π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := hge_int
      _ = ∑ k ∈ Finset.range (Y + 1), ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
          hsum_int.symm
      _ ≤ ∑ k ∈ Finset.range (Y + 1), (1 / R) * g ((k : ℝ) / R) := Finset.sum_le_sum hstep
      _ = (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := (Finset.mul_sum _ _ _).symm
  -- Step 2: Upper bound (1 / R) * ∑_{k=0}^Y g(k / R) ≤ π / 4 + 1 / R
  have hupper : (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) ≤ π / 4 + 1 / R := by
    have hsplit0 : ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) =
        g 0 + ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hg0 : g 0 = 1 := by simp [g]
    have hstep : ∀ k ∈ Finset.range Y,
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) ≤
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R),
          g (((k + 1 : ℕ) : ℝ) / R) ≤ g t := by
        intro t ht
        exact hg_anti (le_trans (div_nonneg (Nat.cast_nonneg k) hR_pos.le) ht.1) ht.2
      calc
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R)
            = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g (((k + 1 : ℕ) : ℝ) / R) := by
              push_cast; ring
        _ = ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g (((k + 1 : ℕ) : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                (hcont.intervalIntegrable _ _) hbd
    have hsum_int : ∑ k ∈ Finset.range Y,
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / R) (n := Y)
        (fun k _ => hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      simpa using htel
    have hle_int : ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t ≤ π / 4 := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have hY1 : (Y : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr hY_le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 ((Y : ℝ) / R))
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) ((Y : ℝ) / R) 1)
      have htail_nn : 0 ≤ ∫ t in ((Y : ℝ) / R)..1, g t :=
        intervalIntegral.integral_nonneg hY1 fun t _ => hg_nn t
      linarith
    have hsum_le : (1 / R) * ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R) ≤ π / 4 := by
      calc
        (1 / R) * ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R)
            = ∑ k ∈ Finset.range Y, (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range Y, ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
            Finset.sum_le_sum hstep
        _ = ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := hsum_int
        _ ≤ π / 4 := hle_int
    rw [hsplit0, hg0, mul_add, mul_one]
    linarith
  -- Step 3: Pair negative and positive y
  have hsym : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), g ((y : ℝ) / R) =
      2 * (∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R)) - 1 := by
    have hunion : Finset.Icc (-(Y : ℤ)) (Y : ℤ) =
        Finset.Icc (-(Y : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (Y : ℤ) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(Y : ℤ)) (-1)) (Finset.Icc (0 : ℤ) (Y : ℤ)) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hpos : ∑ y ∈ Finset.Icc (0 : ℤ) (Y : ℤ), g ((y : ℝ) / R) =
        ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := by
      refine Finset.sum_bij (fun y _ => y.toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc, Finset.mem_range] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [Finset.mem_Icc] at hy₁ hy₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [Finset.mem_Icc] at hy
        have : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy.1
        rw [this]
    have hneg : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (-1), g ((y : ℝ) / R) =
        ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) - 1 := by
      have h0 : ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) =
          1 + ∑ k ∈ Finset.Icc 1 Y, g ((k : ℝ) / R) := by
        rw [Finset.sum_range_succ']
        have hg0 : g ((0 : ℕ) / R) = 1 := by simp [g]
        rw [hg0, add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          exact ⟨k - 1, by omega, by omega⟩
        · intro k _; rfl
      rw [h0, add_sub_cancel_left]
      refine Finset.sum_bij (fun y _ => (-y).toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [Finset.mem_Icc] at hy₁ hy₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [Finset.mem_Icc] at hy
        have : (((-y).toNat : ℕ) : ℝ) = -(y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [this, neg_div]
        simp only [g, neg_sq]
    rw [hpos, hneg]; ring
  rw [hsym, mul_sub, mul_one, ← mul_assoc, mul_comm (1 / R) 2, mul_assoc]
  rw [abs_le]; constructor <;> linarith

/-- Boxed ellipse set of lattice points `(x, y)` with `a*x^2 + b*x*y + c*y^2 ≤ X`. -/
noncomputable def ellipseBox (a b c : ℤ) (X : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 * (X : ℤ)) (2 * (X : ℤ)) ×ˢ Finset.Icc (-2 * (X : ℤ)) (2 * (X : ℤ))).filter
    (fun xy : ℤ × ℤ => a * xy.1 ^ 2 + b * xy.1 * xy.2 + c * xy.2 ^ 2 ≤ (X : ℤ))

lemma ellipseBox_card_fiber_eq {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    (ellipseBox a b c X).card =
      ∑ y ∈ Finset.Icc (-(⌊Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ))
        (⌊Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ),
        (Finset.Icc
          ⌈(-(b : ℝ) * (y : ℝ) - Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
          ⌊(-(b : ℝ) * (y : ℝ) + Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hX1 : 1 ≤ X := le_trans hp hXp
  have h4a_le_p : (a : ℤ) ≤ (p : ℤ) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
    nlinarith
  set R : ℝ := Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hmaps : ∀ xy ∈ ellipseBox a b c X, xy.2 ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ) := by
    intro xy hxy
    simp only [ellipseBox, Finset.mem_filter] at hxy
    have hcs : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
      nlinarith [hxy.2, hdisc]
    have hpy : (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by
      have h1 : (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by nlinarith [sq_nonneg (2 * a * xy.1 + b * xy.2)]
      exact_mod_cast h1
    have hy_sq : (xy.2 : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq, le_div_iff₀ hp_pos]; linarith
    have hy_abs : |(xy.2 : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]; exact Real.sqrt_le_sqrt hy_sq
    have hy_nat : xy.2.natAbs ≤ Y := by
      refine Nat.le_floor ?_
      have : (xy.2.natAbs : ℝ) = |(xy.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    simp only [Finset.mem_Icc]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_Icc] at hy
  have hy_abs : |(y : ℝ)| ≤ R := by
    have : |(y : ℝ)| ≤ (Y : ℝ) := abs_le.mpr ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    linarith
  have hdisc_nn : 0 ≤ 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 := by
    have hsq : (y : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hy_abs]
    rw [hR_sq, le_div_iff₀ hp_pos] at hsq; linarith
  set D := Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
  set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
  set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
  refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, ellipseBox] at hxy
    rcases hxy with ⟨⟨_, hev⟩, rfl⟩
    have hcs : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 ≤ D ^ 2 := by
      rw [Real.sq_sqrt hdisc_nn]
      have hz : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
        nlinarith [hev, hdisc]
      have hr : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 +
          (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by exact_mod_cast hz
      linarith
    have habs : |2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)| ≤ D :=
      abs_le_of_sq_le_sq hcs (Real.sqrt_nonneg _)
    have hbounds := abs_le.mp habs
    have hu : u ≤ (xy.1 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
    have hv : (xy.1 : ℝ) ≤ v := by rw [le_div_iff₀ (by linarith)]; linarith
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hu, Int.le_floor.mpr hv⟩
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    simp only [Finset.mem_filter] at hxy₁ hxy₂
    exact Prod.ext heq (hxy₁.2.trans hxy₂.2.symm)
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    have hu : u ≤ (x : ℝ) := le_trans (Int.le_ceil u) (Int.cast_le.mpr hx.1)
    have hv : (x : ℝ) ≤ v := le_trans (Int.cast_le.mpr hx.2) (Int.floor_le v)
    have hlin1 : -D ≤ 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hu; linarith
    have hlin2 : 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) ≤ D := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hv; linarith
    have hcsR : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 + (p : ℝ) * (y : ℝ) ^ 2 ≤
        4 * (a : ℝ) * (X : ℝ) := by
      have hsq : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 ≤ D ^ 2 := by
        nlinarith only [hlin1, hlin2]
      rw [Real.sq_sqrt hdisc_nn] at hsq; linarith
    have hcsZ : (2 * a * x + b * y) ^ 2 + (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by exact_mod_cast hcsR
    have hev : a * x ^ 2 + b * x * y + c * y ^ 2 ≤ (X : ℤ) := by
      nlinarith only [hcsZ, hdisc, ha]
    have hX1Z : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX1
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hy_box : -2 * (X : ℤ) ≤ y ∧ y ≤ 2 * (X : ℤ) := by
      have hy2 : y ^ 2 ≤ 4 * (X : ℤ) := by
        have h1 : (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, sq_nonneg (2 * a * x + b * y)]
        nlinarith only [h1, h4a_le_p, hpZ, hX1Z]
      have h4X : 4 * (X : ℤ) ≤ (2 * (X : ℤ)) ^ 2 := by nlinarith only [hX1Z]
      exact abs_le.mp (abs_le_of_sq_le_sq (le_trans hy2 h4X) (by omega))
    have hx_box : -2 * (X : ℤ) ≤ x ∧ x ≤ 2 * (X : ℤ) := by
      have haX : (1 : ℤ) ≤ a * (X : ℤ) := by nlinarith only [ha, hX1Z]
      have hlinZ : (2 * a * x + b * y) ^ 2 ≤ (2 * a * (X : ℤ)) ^ 2 := by
        have h1 : (2 * a * x + b * y) ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, hpZ, sq_nonneg y]
        have h2 : 4 * a * (X : ℤ) ≤ (2 * a * (X : ℤ)) ^ 2 := by nlinarith only [haX]
        exact le_trans h1 h2
      have hlin_abs : |2 * a * x + b * y| ≤ 2 * a * (X : ℤ) :=
        abs_le_of_sq_le_sq hlinZ (by nlinarith only [ha, hX1Z])
      have hlin_b := abs_le.mp hlin_abs
      have hby : |b * y| ≤ 2 * a * (X : ℤ) := by
        rw [abs_mul]
        have hyabs : |y| ≤ 2 * (X : ℤ) := abs_le.mpr hy_box
        have hmul := mul_le_mul hba hyabs (abs_nonneg y) (by omega)
        linarith
      have hby_b := abs_le.mp hby
      have h2ax_lo : -(4 * a * (X : ℤ)) ≤ 2 * a * x := by linarith
      have h2ax_hi : 2 * a * x ≤ 4 * a * (X : ℤ) := by linarith
      exact ⟨by nlinarith only [ha, h2ax_lo], by nlinarith only [ha, h2ax_hi]⟩
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, ellipseBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hx_box, hy_box⟩, hev⟩, trivial⟩

lemma ellipseBox_card_approx {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    |(((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ) - 2 * π / Real.sqrt (p : ℝ)| ≤
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
        4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hX1 : 1 ≤ X := le_trans hp hXp
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hE_pos : 1 ≤ (ellipseBox a b c X).card := by
    apply Finset.card_pos.mpr
    refine ⟨(0, 0), ?_⟩
    simp only [ellipseBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  set R : ℝ := Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_ge1 : 1 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hp_pos]
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXp
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have h4aX : 4 * (a : ℝ) * (X : ℝ) = (p : ℝ) * R ^ 2 := by rw [hR_sq]; field_simp [hp_pos.ne']
  have hE_card := ellipseBox_card_fiber_eq hp ha hdisc hba hac hXp
  set S : ℝ := (1 / R) * ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), Real.sqrt (1 - ((y : ℝ) / R) ^ 2)
  have hfiber_approx : |((ellipseBox a b c X).card : ℝ) -
      (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S| ≤ 2 * (Y : ℝ) + 1 := by
    rw [hE_card, Nat.cast_sum]
    simp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hle_sum : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ),
        |((Finset.Icc
            ⌈(-(b : ℝ) * (y : ℝ) - Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
            ⌊(-(b : ℝ) * (y : ℝ) + Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card : ℝ) -
          (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2))| ≤
        ∑ _y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), (1 : ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      set D := Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
      set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
      set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
      have huv : u ≤ v := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [Real.sqrt_nonneg (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)]
      have hD_eq : D = Real.sqrt (p : ℝ) * R * Real.sqrt (1 - ((y : ℝ) / R) ^ 2) := by
        have hrad : 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 =
            ((p : ℝ) * R ^ 2) * (1 - ((y : ℝ) / R) ^ 2) := by
          rw [h4aX]; field_simp [hR_pos.ne']
        change Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) = _
        rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul hp_pos.le, Real.sqrt_sq hR_pos.le]
      have hvu : v - u = (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2)) := by
        have hvu1 : v - u = D / (a : ℝ) := by simp only [u, v]; field_simp [ha_pos.ne']; ring
        rw [hvu1, hD_eq]
        have hp_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        rw [div_eq_iff ha_pos.ne']
        have h1 : (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2)) * (a : ℝ) =
            (4 * (a : ℝ) * (X : ℝ)) / (Real.sqrt (p : ℝ) * R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2) := by ring
        rw [h1, h4aX]
        congr 1
        rw [eq_div_iff (mul_ne_zero hsqrt_p.ne' hR_pos.ne')]
        linear_combination R ^ 2 * hp_eq
      rw [← hvu]
      exact card_int_Icc_real_approx huv
    refine le_trans hle_sum ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    have hnn : 0 ≤ (Y : ℤ) + 1 - (-(Y : ℤ)) := by omega
    have hz : (((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℤ) = (Y : ℤ) + 1 - (-(Y : ℤ)) :=
      Int.toNat_of_nonneg hnn
    have hr : ((((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℕ) : ℝ) = (((Y : ℤ) + 1 - (-(Y : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [hr]; push_cast; ring_nf; rfl
  have hriem := riemann_sqrt_one_sub_sq_approx hR_ge1
  have hcast_sub : (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) = ((ellipseBox a b c X).card : ℝ) - 1 := by
    rw [Nat.cast_sub hE_pos, Nat.cast_one]
  rw [hcast_sub]
  have hrew : (((ellipseBox a b c X).card : ℝ) - 1) / (X : ℝ) - 2 * π / Real.sqrt (p : ℝ) =
      ((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / Real.sqrt (p : ℝ)) * (S - π / 2) := by
    field_simp [hX_pos.ne', hsqrt_p.ne']; ring
  rw [hrew]
  have h4p : 0 < 4 / Real.sqrt (p : ℝ) := by positivity
  calc
    |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / Real.sqrt (p : ℝ)) * (S - π / 2)|
        ≤ |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ)| +
            |(4 / Real.sqrt (p : ℝ)) * (S - π / 2)| := abs_add_le _ _
    _ = |(((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1| / (X : ℝ) +
            (4 / Real.sqrt (p : ℝ)) * |S - π / 2| := by
          rw [abs_div, abs_of_pos hX_pos, abs_mul, abs_of_pos h4p]
    _ ≤ (|((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S| + 1) / (X : ℝ) +
            (4 / Real.sqrt (p : ℝ)) * (1 / R) := by
          gcongr
          · simpa only [abs_one] using
              abs_sub (((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) 1
    _ ≤ (2 * (Y : ℝ) + 1 + 1) / (X : ℝ) + (4 / Real.sqrt (p : ℝ)) * (1 / R) := by gcongr
    _ ≤ (2 * R + 2) / (X : ℝ) + 4 / (Real.sqrt (p : ℝ) * R) := by
          have h1 : (4 / Real.sqrt (p : ℝ)) * (1 / R) = 4 / (Real.sqrt (p : ℝ) * R) := by ring
          have h2 : 2 * (Y : ℝ) + 1 + 1 ≤ 2 * R + 2 := by linarith
          rw [h1]; gcongr

/-- Lattice point count in the ellipse `a*x^2 + b*x*y + c*y^2 ≤ X` divided by `X` tends to `2π / √p`. -/
lemma tendsto_ellipse_card_div {p : ℕ} {a b c : ℤ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) :
    Tendsto (fun X : ℕ => (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * π / Real.sqrt (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hR_tendsto : Tendsto (fun X : ℕ => Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun X : ℕ => (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hlin' : Tendsto (fun X : ℕ => 4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) atTop atTop :=
      hlin.congr fun X => by ring
    exact Real.tendsto_sqrt_atTop.comp hlin'
  have ht1 : Tendsto (fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ)) atTop (𝓝 0) := by
    have hsqrt_X : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have ha1 : Tendsto (fun X : ℕ => (2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ))) / Real.sqrt (X : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ)))).div_atTop hsqrt_X
    have ha2 : Tendsto (fun X : ℕ => (2 : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hsum := ha1.add ha2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have hsqrt_X_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    have hmul : Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) =
        Real.sqrt (4 * (a : ℝ) / (p : ℝ)) * Real.sqrt (X : ℝ) := by
      rw [show 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) = (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hmul, add_div]
    congr 1
    rw [div_eq_div_iff hsqrt_X_pos.ne' hX_pos.ne']
    have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    linear_combination (2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ))) * hsqX.symm
  have ht2 : Tendsto (fun X : ℕ =>
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    have hden : Tendsto (fun X : ℕ =>
        Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hsqrt_p hR_tendsto
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden
  have hrhs : Tendsto (fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) ?_ hrhs
  filter_upwards [eventually_ge_atTop p] with X hXp
  simpa only [Real.norm_eq_abs, abs_abs] using ellipseBox_card_approx hp ha hdisc hba hac hXp

end ClassSevenEllipse

namespace ClassSevenLimits

open scoped Real BigOperators
open Filter Topology
open ClassSeven ClassSevenForms ClassSevenEllipse

lemma sum_repSet_card_eq_sum_ellipseBox {p : ℕ} (hp : p.Prime) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (repSet p n).card =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) := by
  have hzero_mem : ∀ f ∈ RedForms p, ((0 : ℤ), (0 : ℤ)) ∈ ellipseBox f.1 f.2.1 f.2.2 X := by
    intro f _
    simp only [ellipseBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  have hrhs : ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).erase (0, 0)).card := by
    refine Finset.sum_congr rfl fun f hf => ?_
    exact (Finset.card_erase_of_mem (hzero_mem f hf)).symm
  rw [hrhs, ← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun (s : Σ _ : ℕ, (ℤ × ℤ × ℤ) × ℤ × ℤ) _ => (⟨s.2.1, s.2.2⟩ : Σ _ : ℤ × ℤ × ℤ, ℤ × ℤ))
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_repSet_iff hp] at hs
    rcases hs with ⟨⟨hn1, hnX⟩, hf, hev⟩
    simp only [Finset.mem_sigma, Finset.mem_erase, ellipseBox, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro h0
      rw [h0] at hev
      simp only [evalForm] at hev
      omega
    · have hb := rep_coords_bound hp ((mem_RedForms_iff hp s.2.1).mp hf) hev
      have hxb := abs_le.mp hb.1
      have hyb := abs_le.mp hb.2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · change evalForm s.2.1 s.2.2.1 s.2.2.2 ≤ (X : ℤ)
      rw [hev]; exact_mod_cast hnX
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_sigma, mem_repSet_iff hp] at hs₁ hs₂
    have hf_eq : s₁.2.1 = s₂.2.1 := congrArg Sigma.fst heq
    have hxy_eq : s₁.2.2 = s₂.2.2 := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    have hn_eq : s₁.1 = s₂.1 := by
      have hz : (s₁.1 : ℤ) = (s₂.1 : ℤ) := by
        rw [← hs₁.2.2, ← hs₂.2.2, hf_eq, hxy_eq]
      exact_mod_cast hz
    cases s₁; cases s₂
    dsimp only at hn_eq hf_eq hxy_eq
    subst hn_eq
    congr 1
    exact Prod.ext hf_eq hxy_eq
  · intro u hu
    simp only [Finset.mem_sigma, Finset.mem_erase, ellipseBox, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨hf, hne0, _, hev_le⟩
    have hred := (mem_RedForms_iff hp u.1).mp hf
    have hev_le' : evalForm u.1 u.2.1 u.2.2 ≤ (X : ℤ) := hev_le
    have hev_pos : 0 < evalForm u.1 u.2.1 u.2.2 := by
      have ha0 : 0 < u.1.1 := hred.1.1
      have hdisc := hred.1.2
      have hcs : 4 * u.1.1 * evalForm u.1 u.2.1 u.2.2 =
          (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        simp only [evalForm]; nlinarith [hdisc]
      have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hpos_rhs : 0 < (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        by_cases hy0 : u.2.2 = 0
        · have hx0 : u.2.1 ≠ 0 := fun hx => hne0 (Prod.ext hx hy0)
          rw [hy0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have : 2 * u.1.1 * u.2.1 ≠ 0 := by
            intro h; rcases mul_eq_zero.mp h with h1 | h2
            · omega
            · exact hx0 h2
          exact sq_pos_of_ne_zero this
        · have : 0 < (p : ℤ) * u.2.2 ^ 2 := mul_pos hp0 (sq_pos_of_ne_zero hy0)
          nlinarith [sq_nonneg (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2)]
      nlinarith
    set n : ℕ := (evalForm u.1 u.2.1 u.2.2).toNat
    have hn_cast : (n : ℤ) = evalForm u.1 u.2.1 u.2.2 := Int.toNat_of_nonneg hev_pos.le
    refine ⟨⟨n, (u.1, u.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_repSet_iff hp]
    refine ⟨⟨by omega, by omega⟩, hf, hn_cast.symm⟩

theorem dirichlet_class_number_formula (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (h8 : p % 8 = 7) :
    LVal p = ((RedForms p).card : ℝ) * π / Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have h1 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ Finset.Icc 1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * LVal p)) := by
    have hhyp := tendsto_hyperbola_sum (p := p) (LVal p) (tendsto_LPartial p h8)
      (fun {M N f} hlt hnn hanti => by
        have hf_all : ∀ n, 0 ≤ (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n; split_ifs with h
          · exact hnn n h.1 h.2
          · exact le_rfl
        have hanti_all : ∀ n, M + 1 ≤ n →
            (if M + 1 ≤ n + 1 ∧ n + 1 ≤ N then f (n + 1) else 0) ≤
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n hn
          by_cases h1 : M + 1 ≤ n + 1 ∧ n + 1 ≤ N <;> by_cases h2 : M + 1 ≤ n ∧ n ≤ N
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hanti n hn h1.2
          · omega
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hnn n h2.1 h2.2
          · simp only [h1, h2, ↓reduceIte, le_rfl]
        have hb := abel_sum_Icc_bound p h8 hlt.le hf_all hanti_all
        have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) *
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) =
            ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Icc] at hn; simp [hn.1, hn.2]
        rw [hsum_eq] at hb
        simpa [show M + 1 ≤ M + 1 ∧ M + 1 ≤ N by omega] using hb)
    refine hhyp.congr fun X => ?_
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    have hz := repSet_card_eq_two_mul_sum_legendre (p := p) (n := n) hp3 h8 hn.1
    have hr : (((repSet p n).card : ℤ) : ℝ) = ((2 * ∑ d ∈ n.divisors, legendreSym p d : ℤ) : ℝ) := by
      exact_mod_cast hz
    simpa [Int.cast_sum] using hr.symm
  have h2 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ Finset.Icc 1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)))) := by
    have hsum : Tendsto (fun X : ℕ =>
        ∑ f ∈ RedForms p, (((ellipseBox f.1 f.2.1 f.2.2 X).card - 1 : ℕ) : ℝ) / (X : ℝ))
        atTop (𝓝 (∑ _f ∈ RedForms p, (2 * π / Real.sqrt (p : ℝ)))) := by
      refine tendsto_finsetSum _ fun f hf => ?_
      have hred := (mem_RedForms_iff hp f).mp hf
      exact tendsto_ellipse_card_div hp.pos hred.1.1 hred.1.2 hred.2.1 hred.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.congr fun X => ?_
    rw [sum_repSet_card_eq_sum_ellipseBox hp X, Nat.cast_sum, Finset.sum_div]
  have heq : 2 * LVal p = ((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)) :=
    tendsto_nhds_unique h1 h2
  linarith [show ((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)) =
    2 * (((RedForms p).card : ℝ) * π / Real.sqrt (p : ℝ)) by ring]

end ClassSevenLimits

namespace ClassSeven
open Real Finset

private theorem splitSum {I J : Finset ℕ} (F : ℕ → ℝ) {g h : ℕ → ℕ}
    (hg : Set.InjOn g I) (hh : Set.InjOn h I)
    (hd : Disjoint (I.image g) (I.image h)) (he : J = I.image g ∪ I.image h) :
    ∑ r ∈ J, F r = ∑ x ∈ I, F (g x) + ∑ x ∈ I, F (h x) := by
  rw [he, Finset.sum_union hd, Finset.sum_image (by exact hg), Finset.sum_image (by exact hh)]

theorem weighted_half (p : ℕ) [Fact p.Prime] (h8 : p%8=7) :
    ∑ x ∈ Icc 1 (p-1), (x:ℝ) * (legendreSym p x : ℝ) =
      -(p:ℝ) * ∑ x ∈ Icc 1 ((p-1)/2), (legendreSym p x : ℝ) := by
  let m:ℕ := (p-1)/2
  let I := Icc 1 m
  let J := Icc 1 (p-1)
  let X (r : ℕ) : ℝ := (legendreSym p r : ℝ)
  let F (r : ℕ) := (r:ℝ)*X r
  have p_eq : p=2*m+1 := by dsimp [m]; omega
  have hsum (k : ℕ) (hk : k=1 ∨ k=2) :
      ∑ r ∈ J, F r = (2*k : ℕ) * (∑ x ∈ I, (x:ℝ)*X x) - (p:ℝ) * ∑ x ∈ I, X x := by
    have hg : Set.InjOn (fun x => k*x) I := by
      intro a _ b _ h
      rcases hk with rfl|rfl <;> simp_all
    have hh : Set.InjOn (fun x => p-k*x) I := by
      intro a ha b hb h; simp only [I,Finset.mem_coe,mem_Icc] at ha hb
      rcases hk with rfl|rfl <;> (try dsimp at h) <;> omega
    have hd : Disjoint (I.image (fun x => k*x)) (I.image (fun x => p-k*x)) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hy
      simp only [I,mem_Icc] at ha hb
      rcases hk with rfl|rfl <;> omega
    have he : J = I.image (fun x => k*x) ∪ I.image (fun x => p-k*x) := by
      ext r
      simp only [I,J,mem_Icc,mem_union,mem_image]
      constructor
      · rintro ⟨lo,hi⟩
        rcases hk with rfl|rfl
        · by_cases h : r ≤ m
          · exact Or.inl ⟨r,⟨lo,h⟩,by omega⟩
          · exact Or.inr ⟨p-r,⟨by omega,by omega⟩,by omega⟩
        · by_cases h : r%2=0
          · exact Or.inl ⟨r/2,⟨by omega,by omega⟩,by omega⟩
          · exact Or.inr ⟨(p-r)/2,⟨by omega,by omega⟩,by omega⟩
      · rintro (⟨x,⟨l,u⟩,rfl⟩|⟨x,⟨l,u⟩,rfl⟩) <;> rcases hk with rfl|rfl <;> omega
    rw [splitSum F hg hh hd he, ←Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxt := Finset.mem_Icc.mp hx
    have hkp : k*x ≤ p := by rcases hk with rfl|rfl <;> omega
    have hc : X (k*x) = X x := by
      rcases hk with rfl|rfl
      · simp
      · simp [X,legendreSym.mul,legendre_two_of_mod8 p h8]
    have hn : X (p-k*x) = -X x := by
      change (legendreSym p ((p - k*x : ℕ) : ℤ) : ℝ) = -X x
      rw [legendre_sub_self p h8 hkp, Int.cast_neg]
      exact congrArg Neg.neg hc
    dsimp only [F]
    rw [hc,hn,Nat.cast_sub hkp,Nat.cast_mul,Nat.cast_mul]
    push_cast
    ring
  have h1 := hsum 1 (Or.inl rfl)
  have h2 := hsum 2 (Or.inr rfl)
  norm_num at h1 h2
  change ∑r∈J, F r = -_ * ∑x∈I, X x
  linarith

end ClassSeven

namespace ClassSeven
open Finset Real

theorem sineGauss_positive_branch (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    sineGauss p = Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have hodd : p%2=1 := by omega
  have he := (QuadraticSign.quadSum_eq_gaussSum hp hodd).symm.trans
    (QuadraticSign.landsberg_schaar_prime hp hodd)
  rw [if_neg (by omega : ¬ p%4=1)] at he
  have ex (a : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (a:ℂ) / (p:ℂ)) =
      eC ((a:ℝ)/p) := by simp only [eC,Complex.ofReal_div,Complex.ofReal_natCast]; congr 1; ring
  simp_rw [ex] at he
  have hi := congrArg Complex.im he
  rw [Complex.im_sum] at hi
  simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,one_mul,
    eC_im] at hi
  have parts : range p = insert 0 (Icc 1 (p-1)) := by
    ext r; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [parts,Finset.sum_insert (by simp)] at hi
  simp only [Nat.cast_zero, zero_div,mul_zero,Real.sin_zero,zero_add] at hi
  rw [sineGauss]
  convert hi using 1
  apply Finset.sum_congr rfl
  intro x _
  rw [jacobiSym.legendreSym.to_jacobiSym]
  congr 2
  ring

end ClassSeven

namespace ClassSeven

theorem reduced_form_count {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a319882.h p = (ClassSevenForms.RedForms p).card := by
  unfold OMA.S_oeis_a319882.h
  rw [← Set.ncard_coe_finset]
  congr 1
  ext f
  rw [Set.mem_ofPred_eq,Finset.mem_coe,ClassSevenForms.mem_RedForms_iff hp]
  change _ ↔ (0 < f.1 ∧ _) ∧ _ ∧ _ ∧ _
  constructor
  · rintro ⟨hd,h1,h2,h3⟩
    have hn : 0 ≤ f.1 := (abs_nonneg _).trans h1
    have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
    have hpos : 0 < f.1 := by
      by_contra! he
      have h0 : f.1=0 := by omega
      rw [h0] at hd
      nlinarith [sq_nonneg f.2.1]
    exact ⟨⟨hpos,hd⟩,h1,h2,fun he => by by_contra! h; have := h3 h; tauto⟩
  · rintro ⟨⟨_,hd⟩,h1,h2,h3⟩
    exact ⟨hd,h1,h2,fun hb => ⟨fun h => (not_le.mpr hb) (h3 (Or.inl h)),fun h => (not_le.mpr hb) (h3 (Or.inr h))⟩⟩

theorem dirichlet_excess (p : ℕ) (hp : p.Prime) (h8 : p%8=7) :
    (∑ x ∈ Finset.Icc 1 ((p-1)/2), jacobiSym (x:ℤ) p) = (OMA.S_oeis_a319882.h p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sineGauss_mul_LVal p h8
  rw [sineGauss_positive_branch p h8,ClassSevenLimits.dirichlet_class_number_formula p (by omega) h8,
    ←reduced_form_count hp,weighted_half p h8] at h
  have hs : Real.sqrt (p:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hs,hp0] at h
  have hcancel := h.symm
  simp_rw [jacobiSym.legendreSym.to_jacobiSym] at hcancel
  exact_mod_cast hcancel

end ClassSeven


end


theorem OMA.solution : type_of% @OMA.S_oeis_a319882.main := by
  exact A319882Parity.main ClassSeven.dirichlet_excess
