import OMAStatements.S_oeis_a165235

namespace OMA.S_oeis_a165235

private theorem two_le_pow (k : ℕ) (hk : 1 ≤ k) : 2 ≤ (2 : ℕ) ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  have := pow_pos (by decide : 0 < (2 : ℕ)) i
  norm_num
  omega

private theorem successive_gap (p k : ℕ) (hk : 1 ≤ k) :
    value p (k + 1) - value p k = 2 ^ k := by
  have h := two_le_pow k hk
  simp only [value, shift, pow_succ]
  omega

private theorem shifts_admissible (n : ℕ) : Admissible (shifts n) := by
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  by_cases h2 : q = 2
  · subst q
    refine ⟨1, ?_⟩
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    have ht : 2 ∣ shift (i.val + 1) := by
      simp only [shift, pow_succ]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl 2)
    have hz : (shift (i.val + 1) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ht
    simpa only [Int.cast_natCast, hz, add_zero] using
      (one_ne_zero : (1 : ZMod 2) ≠ 0)
  · refine ⟨2, ?_⟩
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    have hpow := two_le_pow (i.val + 1) (by omega)
    have hadd : 2 + shift (i.val + 1) = 2 ^ (i.val + 1) := by
      unfold shift
      omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod q)) hadd
    push_cast at hcast
    have hz : (2 : ZMod q) ≠ 0 := by
      intro hz
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 q).1 hz))
    rw [Int.cast_natCast, hcast]
    exact pow_ne_zero _ hz

private theorem conditional_infinitude (h : PrimeKTuple) (n : ℕ) :
    {p : ℕ | IsStart n p}.Infinite := by
  apply (h (shifts n) (shifts_admissible n)).mono
  intro p hp
  change 0 < p ∧ ∀ b ∈ shifts n, ((p : ℤ) + b).toNat.Prime at hp
  intro k hk hk'
  let i : Fin (n + 1) := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have hm : (shift k : ℤ) ∈ shifts n := by
    exact List.mem_ofFn.mpr ⟨i, by rw [hi]⟩
  have H := hp.2 _ hm
  rw [← Int.natCast_add, Int.toNat_natCast] at H
  exact H

private theorem first_twin : a 1 = firstTwin := by
  unfold a firstTwin
  congr 1
  ext p
  change IsStart 1 p ↔ p.Prime ∧ (p + 2).Prime
  constructor
  · intro h
    exact ⟨h 1 (by decide) (by decide), h 2 (by decide) (by decide)⟩
  · intro h k hk hk'
    interval_cases k
    · exact h.1
    · exact h.2

private theorem first_triple : a 2 = firstTriple := by
  unfold a firstTriple
  congr 1
  ext p
  change IsStart 2 p ↔ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime
  constructor
  · intro h
    exact ⟨h 1 (by decide) (by decide), h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)⟩
  · intro h k hk hk'
    interval_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2


-- Modular exponentiation for Fermat witnesses and Lucas primality certificates.

private def powerMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
    if e = 0 then 1 else
      let b := powerMod m a fuel (e / 2)
      let b2 := (b * b) % m
      if e % 2 = 0 then b2 else (b2 * a) % m

private theorem powerMod_cast (m a fuel e : ℕ) (he : e < 2 ^ fuel) :
    (powerMod m a fuel e : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by norm_num at he; omega
    subst e
    simp [powerMod]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [hz, powerMod]
    have he' : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    have hsplit := Nat.mod_add_div e 2
    simp only [powerMod, if_neg hz]
    split
    · rename_i h
      have hE : e = (e / 2) * 2 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ he', ← pow_two, ← pow_mul, ← hE]
    · rename_i h
      have hE : e = (e / 2) * 2 + 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih _ he',
        ← pow_two, ← pow_mul, ← pow_succ, ← hE]

private theorem fermat_pass {m : ℕ} (hm : m.Prime) (hm₂ : 2 < m)
    (hm₄₈ : m - 1 < 2 ^ 48) :
    powerMod m 2 48 (m - 1) = 1 := by
  have : Fact m.Prime := ⟨hm⟩
  have h2 : (2 : ZMod m) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 m).1 hz
    exact (not_le_of_gt hm₂) (Nat.le_of_dvd (by decide) hd)
  have hc := powerMod_cast m 2 48 (m - 1) hm₄₈
  rw [Nat.cast_ofNat, ZMod.pow_card_sub_one_eq_one h2] at hc
  have hc' : (powerMod m 2 48 (m - 1) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [Nat.cast_one]; exact hc
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hc'
  have hlt : powerMod m 2 48 (m - 1) < m := by
    have hmpos := hm.pos
    unfold powerMod
    split
    · omega
    · split <;> apply Nat.mod_lt _ hmpos
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 1 < m by omega)] using hmod

private theorem factor_dvd_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ d ∈ fs, Nat.Prime d) (hd : q ∣ fs.prod) :
    q ∈ fs := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons d fs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq (hf d (List.mem_cons_self))).1 hd
      subst d
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hd)

private theorem prime_certificate (p a : ℕ) (fs : List ℕ)
    (hp : 1 < p) (hb : p - 1 < 2 ^ 48)
    (hprod : fs.prod = p - 1) (hf : ∀ d ∈ fs, Nat.Prime d)
    (hone : powerMod p a 48 (p - 1) = 1)
    (hne : fs.all (fun q => powerMod p a 48 ((p - 1) / q) != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powerMod_cast p a 48 _ hb, hone, Nat.cast_one]
  · intro q hq hd
    have hmem := factor_dvd_mem hq fs hf (hprod ▸ hd)
    have hne' : powerMod p a 48 ((p - 1) / q) ≠ 1 := by
      simpa using (List.all_eq_true.mp hne q hmem)
    have hdiv : (p - 1) / q < 2 ^ 48 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hb
    have hnotzero : (p - 1) / q ≠ 0 :=
      ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq.pos)
    have hmod : powerMod p a 48 ((p - 1) / q) < p := by
      unfold powerMod
      rw [if_neg hnotzero]
      split <;> apply Nat.mod_lt _ (by omega)
    rw [← powerMod_cast p a 48 _ hdiv]
    intro he
    have he' : (powerMod p a 48 ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_one]; exact he
    have hsame := (ZMod.natCast_eq_natCast_iff _ _ _).1 he'
    exact hne' (by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hmod, Nat.mod_eq_of_lt hp] using hsame)
set_option maxRecDepth 4096 in
private theorem prime_77761 : Nat.Prime 77761 := by
  apply prime_certificate 77761 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_282299 : Nat.Prime 282299 := by
  apply prime_certificate 282299 2 [2, 191, 739] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_3687911226553 : Nat.Prime 3687911226553 := by
  apply prime_certificate 3687911226553 5 [2, 2, 2, 3, 7, 77761, 282299] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_77761
    · exact prime_282299
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_14751644906213 : Nat.Prime 14751644906213 := by
  apply prime_certificate 14751644906213 2 [2, 2, 3687911226553] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3687911226553
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812427 : Nat.Prime 29503289812427 := by
  apply prime_certificate 29503289812427 2 [2, 14751644906213] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · norm_num
    · exact prime_14751644906213
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_679127 : Nat.Prime 679127 := by
  apply prime_certificate 679127 5 [2, 7, 179, 271] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_1206749 : Nat.Prime 1206749 := by
  apply prime_certificate 1206749 2 [2, 2, 29, 101, 103] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812429 : Nat.Prime 29503289812429 := by
  apply prime_certificate 29503289812429 2 [2, 2, 3, 3, 679127, 1206749] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_679127
    · exact prime_1206749
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_607163521 : Nat.Prime 607163521 := by
  apply prime_certificate 607163521 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 101, 101] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812433 : Nat.Prime 29503289812433 := by
  apply prime_certificate 29503289812433 3 [2, 2, 2, 2, 3037, 607163521] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_607163521
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_63689 : Nat.Prime 63689 := by
  apply prime_certificate 63689 3 [2, 2, 2, 19, 419] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_11489 : Nat.Prime 11489 := by
  apply prime_certificate 11489 3 [2, 2, 2, 2, 2, 359] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_137869 : Nat.Prime 137869 := by
  apply prime_certificate 137869 11 [2, 2, 3, 11489] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11489
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_3860333 : Nat.Prime 3860333 := by
  apply prime_certificate 3860333 3 [2, 2, 7, 137869] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_137869
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812441 : Nat.Prime 29503289812441 := by
  apply prime_certificate 29503289812441 37 [2, 2, 2, 3, 5, 63689, 3860333] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_63689
    · exact prime_3860333
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_267611 : Nat.Prime 267611 := by
  apply prime_certificate 267611 2 [2, 5, 7, 3823] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_8563553 : Nat.Prime 8563553 := by
  apply prime_certificate 8563553 3 [2, 2, 2, 2, 2, 267611] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_267611
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_3687911226557 : Nat.Prime 3687911226557 := by
  apply prime_certificate 3687911226557 3 [2, 2, 23, 31, 151, 8563553] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8563553
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812457 : Nat.Prime 29503289812457 := by
  apply prime_certificate 29503289812457 3 [2, 2, 2, 3687911226557] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3687911226557
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_7880152193 : Nat.Prime 7880152193 := by
  apply prime_certificate 7880152193 3 [2, 2, 2, 2, 2, 2, 2, 11, 1481, 3779] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_15760304387 : Nat.Prime 15760304387 := by
  apply prime_certificate 15760304387 2 [2, 7880152193] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · norm_num
    · exact prime_7880152193
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_1229303742187 : Nat.Prime 1229303742187 := by
  apply prime_certificate 1229303742187 2 [2, 3, 13, 15760304387] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15760304387
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812489 : Nat.Prime 29503289812489 := by
  apply prime_certificate 29503289812489 7 [2, 2, 2, 3, 1229303742187] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1229303742187
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_2408825099 : Nat.Prime 2408825099 := by
  apply prime_certificate 2408825099 2 [2, 17, 23, 463, 6653] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812553 : Nat.Prime 29503289812553 := by
  apply prime_certificate 29503289812553 3 [2, 2, 2, 1531, 2408825099] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2408825099
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_13183 : Nat.Prime 13183 := by
  apply prime_certificate 13183 3 [2, 3, 13, 13, 13] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_365683 : Nat.Prime 365683 := by
  apply prime_certificate 365683 2 [2, 3, 59, 1033] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812681 : Nat.Prime 29503289812681 := by
  apply prime_certificate 29503289812681 21 [2, 2, 2, 3, 3, 5, 17, 13183, 365683] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13183
    · exact prime_365683
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_1678349 : Nat.Prime 1678349 := by
  apply prime_certificate 1678349 2 [2, 2, 7, 7, 8563] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_3356699 : Nat.Prime 3356699 := by
  apply prime_certificate 3356699 2 [2, 1678349] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · norm_num
    · exact prime_1678349
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_161121553 : Nat.Prime 161121553 := by
  apply prime_certificate 161121553 5 [2, 2, 2, 2, 3, 3356699] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3356699
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289812937 : Nat.Prime 29503289812937 := by
  apply prime_certificate 29503289812937 3 [2, 2, 2, 47, 487, 161121553] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_161121553
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_13693 : Nat.Prime 13693 := by
  apply prime_certificate 13693 6 [2, 2, 3, 7, 163] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_54773 : Nat.Prime 54773 := by
  apply prime_certificate 54773 2 [2, 2, 13693] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_13693
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_988981289 : Nat.Prime 988981289 := by
  apply prime_certificate 988981289 3 [2, 2, 2, 37, 61, 54773] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_54773
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289813449 : Nat.Prime 29503289813449 := by
  apply prime_certificate 29503289813449 43 [2, 2, 2, 3, 11, 113, 988981289] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_988981289
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_26119 : Nat.Prime 26119 := by
  apply prime_certificate 26119 3 [2, 3, 3, 1451] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_1023163 : Nat.Prime 1023163 := by
  apply prime_certificate 1023163 2 [2, 3, 7, 17, 1433] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_160343966383 : Nat.Prime 160343966383 := by
  apply prime_certificate 160343966383 3 [2, 3, 26119, 1023163] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_26119
    · exact prime_1023163
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289814473 : Nat.Prime 29503289814473 := by
  apply prime_certificate 29503289814473 3 [2, 2, 2, 23, 160343966383] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_160343966383
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_838091 : Nat.Prime 838091 := by
  apply prime_certificate 838091 2 [2, 5, 11, 19, 401] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_5028547 : Nat.Prime 5028547 := by
  apply prime_certificate 5028547 2 [2, 3, 838091] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_838091
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289816521 : Nat.Prime 29503289816521 := by
  apply prime_certificate 29503289816521 14 [2, 2, 2, 3, 5, 13, 3761, 5028547] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5028547
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_2304691 : Nat.Prime 2304691 := by
  apply prime_certificate 2304691 11 [2, 3, 5, 17, 4519] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_1880627857 : Nat.Prime 1880627857 := by
  apply prime_certificate 1880627857 5 [2, 2, 2, 2, 3, 17, 2304691] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2304691
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem prime_29503289820617 : Nat.Prime 29503289820617 := by
  apply prime_certificate 29503289820617 3 [2, 2, 2, 37, 53, 1880627857] (by decide) (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1880627857
  · decide
  · decide

private theorem upper_witness : IsStart 12 29503289812427 := by
  intro k hk hk'
  interval_cases k
  · exact prime_29503289812427
  · exact prime_29503289812429
  · exact prime_29503289812433
  · exact prime_29503289812441
  · exact prime_29503289812457
  · exact prime_29503289812489
  · exact prime_29503289812553
  · exact prime_29503289812681
  · exact prime_29503289812937
  · exact prime_29503289813449
  · exact prime_29503289814473
  · exact prime_29503289816521
  · exact prime_29503289820617

-- The bound uses a residue wheel followed by a segmented sieve.

private def exponents : List ℕ := List.range' 1 13

private def wheel (t : ℕ) : ℕ := 2147 + 4290 * t

-- Refine the wheel by the product 7 * 17 * 19.
private def rowStart (r u : ℕ) : ℕ := wheel (r + 2261 * u)

private def blockWidth : ℕ := 131072

private def forbidden (a q inv k : ℕ) : ℕ :=
  (inv * (q - value (rowStart a 0) k % q)) % q

private def excludedMask (a q inv : ℕ) (ks : List ℕ) : ℕ :=
  match ks with
  | [] => 0
  | k :: rest =>
    let r := forbidden a q inv k
    let other := excludedMask a q inv rest
    if value (rowStart a r) k % q = 0 then (1 <<< r) ||| other else other

private def allowedMask (a q inv : ℕ) : ℕ :=
  ((1 <<< q) - 1) ^^^ excludedMask a q inv exponents

private def repeatMask (width mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | fuel + 1 =>
    let half := repeatMask width mask fuel
    half ||| (half <<< (width <<< fuel))

private def segmentMask (start : ℕ) (data : ℕ × ℕ × ℕ) : ℕ :=
  let (q, inv, fuel) := data
  repeatMask q (allowedMask start q inv) fuel

private def survivors (start : ℕ) (data : List (ℕ × ℕ × ℕ)) : ℕ :=
  data.foldl (fun mask d => mask &&& segmentMask start d) ((1 <<< blockWidth) - 1)

private def listedBits : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (r, _) :: rest => (1 <<< r) ||| listedBits rest
private def rowResidues : List ℕ := [
  9, 34, 50, 58, 59, 72, 78, 85, 97, 128, 129, 135, 142, 148, 153, 191,
  199, 204, 211, 230, 237, 248, 261, 262, 267, 281, 297, 316, 318, 332, 335, 344,
  356, 363, 373, 381, 395, 400, 401, 408, 414, 433, 449, 451, 458, 465, 468, 471,
  484, 503, 514, 527, 533, 534, 552, 582, 584, 590, 601, 603, 604, 622, 629, 636,
  639, 667, 680, 696, 723, 724, 731, 737, 743, 755, 769, 772, 794, 799, 807, 832,
  850, 856, 857, 867, 876, 883, 888, 905, 913, 926, 927, 951, 962, 981, 990, 1002,
  1003, 1009, 1028, 1046, 1060, 1066, 1079, 1095, 1098, 1114, 1122, 1130, 1149, 1168, 1179, 1198,
  1199, 1206, 1217, 1228, 1231, 1247, 1249, 1266, 1268, 1275, 1282, 1287, 1301, 1304, 1325, 1326,
  1332, 1350, 1364, 1389, 1401, 1402, 1415, 1420, 1427, 1434, 1437, 1445, 1472, 1478, 1483, 1513,
  1521, 1522, 1529, 1534, 1553, 1570, 1591, 1597, 1598, 1605, 1627, 1648, 1655, 1665, 1674, 1693,
  1700, 1724, 1725, 1738, 1744, 1760, 1763, 1795, 1801, 1814, 1819, 1826, 1836, 1844, 1857, 1863,
  1877, 1882, 1893, 1896, 1912, 1914, 1920, 1921, 1928, 1931, 1933, 1947, 1959, 1996, 1997, 2010,
  2015, 2029, 2047, 2061, 2064, 2066, 2067, 2073, 2080, 2099, 2124, 2129, 2137, 2148, 2159, 2180,
  2186, 2197, 2199, 2200, 2218, 2235, 2243, 2256]

private def sieveModuli : List (ℕ × ℕ × ℕ) := [
  (23, 20, 13), (29, 15, 13), (31, 9, 13), (37, 23, 12), (41, 5, 12), (43, 27, 12), (47, 34, 12), (53, 1, 12),
  (59, 40, 12), (61, 45, 12), (67, 65, 11), (71, 54, 11), (73, 58, 11), (79, 35, 11), (83, 49, 11), (89, 57, 11),
  (97, 51, 11), (101, 58, 11), (103, 99, 11), (107, 13, 11), (109, 54, 11), (113, 28, 11), (127, 43, 11), (131, 23, 10),
  (137, 102, 10), (139, 52, 10), (149, 127, 10), (151, 14, 10), (157, 114, 10), (163, 10, 10), (167, 125, 10), (173, 7, 10),
  (179, 33, 10), (181, 38, 10), (191, 145, 10), (193, 180, 10), (197, 1, 10), (199, 56, 10), (211, 95, 10), (223, 68, 10),
  (227, 34, 10), (229, 189, 10), (233, 226, 10), (239, 65, 10), (241, 207, 10), (251, 191, 10), (257, 64, 9), (263, 182, 9),
  (269, 107, 9), (271, 257, 9), (277, 102, 9), (281, 66, 9), (283, 109, 9), (293, 125, 9), (307, 86, 9), (311, 304, 9),
  (313, 273, 9), (317, 294, 9), (331, 326, 9), (337, 283, 9), (347, 346, 9), (349, 125, 9), (353, 8, 9), (359, 285, 9),
  (367, 315, 9), (373, 292, 9), (379, 246, 9), (383, 326, 9), (389, 140, 9), (397, 254, 9), (401, 81, 9)]

-- A witness code has exponent k as remainder modulo 16.
-- Its quotient by 16 is a proper divisor, or zero for a Fermat witness.
set_option maxRecDepth 4096 in
private def certificatePart_0 : List (List (ℕ × ℕ)) := [
  [
    (3740, 8056), (3825, 12114), (6074, 14102), (9258, 6553), (11748, 8756), (13103, 8370), (21578, 6549), (29155, 7414),
    (33522, 9009), (35486, 1), (42742, 8156), (47743, 10357), (51310, 12758), (53487, 8924), (53878, 13429), (57922, 14140),
    (63247, 9011), (63981, 10932), (67821, 10548), (68524, 7318), (69842, 9137), (76390, 6941), (81897, 9241), (84882, 10584),
    (98596, 7481), (105106, 15252), (105876, 1), (108440, 9110), (108967, 12604), (114696, 3), (117836, 3), (121856, 7869),
    (123941, 6552), (125231, 8371), (125275, 6903), (127313, 7), (129946, 7476)],
  [
    (3516, 11828), (6023, 8920), (6037, 2), (12189, 7474), (14984, 1), (16994, 1), (23953, 10289), (29645, 10355),
    (31475, 7313), (32345, 8052), (33104, 11830), (35241, 13820), (38753, 7386), (39004, 13756), (45076, 7675), (47118, 7987),
    (49300, 9623), (50863, 12306), (53794, 7796), (55999, 7094), (58200, 7099), (62128, 2), (63641, 9721), (65311, 7794),
    (69056, 7668), (69310, 2), (70992, 1), (78647, 7997), (85258, 7485), (89523, 6907), (89596, 6738), (91278, 1),
    (103905, 2), (106685, 9137), (106949, 10777), (110145, 6939), (111685, 6929), (112926, 13143), (114895, 10585), (115365, 13661),
    (116144, 7034), (120956, 6905), (122233, 12988), (123184, 8148), (124955, 7)],
  [
    (889, 6548), (1179, 12113), (5227, 7094), (14395, 6906), (18470, 1), (23840, 15164), (24241, 9877), (28528, 9238),
    (34351, 10102), (41868, 7029), (44989, 3), (49577, 9627), (52598, 7478), (52831, 6709), (53159, 7474), (60809, 7196),
    (67028, 10459), (76575, 8918), (77510, 6708), (79531, 6747), (79626, 9585), (85630, 8151), (86225, 9242), (90516, 15153),
    (94896, 8378), (99744, 9621), (105318, 10844), (107571, 2), (116930, 7480), (120220, 1), (125696, 9883), (128132, 1)],
  [
    (11428, 1), (13036, 10267), (16317, 7324), (22435, 8755), (23074, 9148), (27107, 10295), (33055, 7097), (36559, 8371),
    (36590, 14100), (41489, 7095), (43824, 3), (48435, 6738), (52775, 9716), (53210, 9907), (71060, 2), (72321, 1),
    (74777, 8666), (77505, 14712), (84231, 1), (84559, 7418), (88716, 8338), (93906, 7415), (94399, 14519), (95092, 6707),
    (95804, 2), (100821, 8763), (101121, 7197), (104795, 6713), (119903, 10556), (122256, 15956)],
  [
    (4617, 10834), (9099, 2), (14146, 8151), (14176, 11738), (14213, 13754), (21987, 9817), (22100, 7189), (25377, 14714),
    (27614, 10108), (27804, 9111), (28001, 6711), (29573, 10263), (35759, 10834), (35874, 9490), (43814, 9622), (50436, 12594),
    (50761, 8050), (53071, 7989), (53437, 6737), (53994, 8764), (58466, 1), (61503, 7668), (62373, 14712), (62491, 10770),
    (74935, 6548), (82419, 15254), (90154, 7419), (90293, 11063), (90684, 11834), (91254, 7416), (93149, 15483), (93926, 1),
    (101793, 9617), (116467, 6545), (120889, 9491), (124363, 10103), (128672, 13437), (130154, 6712)],
  [
    (182, 10577), (731, 12984), (8302, 6905), (11114, 10358), (20481, 9908), (21421, 6550), (25753, 1), (34539, 7669),
    (36871, 6930), (40284, 7415), (41386, 10770), (43664, 11729), (52811, 10107), (56651, 11516), (60219, 6707), (70536, 13239),
    (72941, 9623), (84872, 7315), (87472, 6739), (88256, 7191), (89813, 8667), (93134, 13141), (98036, 7479), (98412, 12311),
    (101026, 7475), (104445, 6907), (107983, 9403), (109574, 10460), (114556, 10261), (114593, 11058), (115660, 7414), (115800, 6554),
    (115919, 2), (122302, 11833)],
  [
    (674, 8377), (3153, 9815), (3906, 2), (6389, 6553), (10200, 10293), (19199, 7388), (35323, 7672), (41247, 7485),
    (42152, 7418), (45029, 7419), (57719, 11735), (68305, 1), (70246, 2), (71985, 11516), (74754, 10267), (77363, 6713),
    (86139, 14711), (91620, 6908), (94583, 4), (96433, 7187), (101380, 7481), (106222, 9591), (110972, 9905), (111338, 9914),
    (113774, 6933), (114133, 7098), (126783, 8148), (128848, 13432), (130276, 7865)],
  [
    (4457, 6717), (16451, 7032), (22251, 1), (22984, 6551), (23076, 7803), (24897, 8379), (31252, 5), (32247, 10102),
    (34495, 12763), (35063, 14580), (37599, 11894), (41440, 11345), (49302, 11900), (53698, 12021), (58596, 7325), (66779, 7991),
    (69737, 11641), (71319, 1), (74845, 8340), (78928, 7034), (85607, 9810), (85985, 10548), (86739, 7991), (87959, 13172),
    (91730, 7414), (107206, 9627), (108885, 9402), (116570, 9714), (118145, 7996), (119036, 3), (121933, 7857), (125526, 3),
    (131049, 7096)],
  [
    (5924, 13143), (7270, 9245), (9091, 4), (10352, 3), (11755, 9148), (12513, 7993), (13250, 11353), (14817, 1),
    (16124, 9885), (16832, 9814), (26163, 8378), (26990, 13654), (27010, 1), (35472, 7089), (39249, 7031), (39612, 2),
    (42046, 1), (49820, 7187), (52603, 1), (52703, 11633), (56130, 9715), (66045, 4), (71551, 7025), (73587, 10770),
    (75241, 7672), (78024, 2), (84688, 1), (85205, 9235), (85292, 10107), (89637, 9144), (98061, 10939), (99741, 12314),
    (102926, 10109), (107021, 2), (110157, 10260), (118961, 15156), (119036, 6705)],
  [
    (644, 9240), (5452, 7419), (13295, 8924), (19023, 2), (29325, 7987), (32862, 9143), (32944, 9244), (37163, 6549),
    (37481, 14515), (38818, 7386), (46233, 1), (49504, 8157), (52808, 1), (57202, 11512), (58031, 8669), (59767, 2),
    (61342, 6904), (64437, 7410), (65351, 6900), (65662, 1), (68508, 6744), (82534, 9592), (82567, 7187), (82841, 8146),
    (84562, 7194), (86227, 9594), (86258, 7032), (89234, 10359), (91077, 8917), (97308, 7030), (100257, 11063), (100298, 1),
    (110606, 6900), (110792, 12177), (112580, 10587), (113044, 7188), (117106, 2)],
  [
    (4048, 10097), (23288, 7098), (25448, 10838), (27391, 6550), (33440, 12181), (43312, 14135), (44311, 9401), (50010, 14993),
    (54129, 7026), (58608, 8055), (59573, 9401), (60732, 10454), (64136, 3), (73874, 6551), (76156, 7676), (94630, 9818),
    (101065, 2), (101718, 9725), (102762, 9907), (107433, 6907), (108275, 6906), (109028, 1), (110243, 13237), (112509, 9722),
    (113949, 1), (116350, 7857), (117323, 1), (119639, 7319), (119856, 7411), (123905, 7997), (126761, 8054), (127205, 10833),
    (128241, 6909)],
  [
    (738, 1), (9955, 6549), (14453, 9236), (14972, 10289), (15174, 8156), (22598, 2), (24263, 7803), (26612, 14038),
    (26946, 9713), (28107, 7324), (33280, 10363), (34379, 13661), (35836, 7036), (38778, 14705), (43839, 12761), (45886, 1),
    (46783, 8342), (49541, 7377), (50416, 10359), (57222, 12029), (60445, 8343), (65850, 9722), (68749, 11223), (70397, 6904),
    (71266, 13145), (72227, 7101), (76902, 7322), (76925, 7316), (77177, 8915), (85544, 1), (86704, 7410), (97888, 9629),
    (98781, 7474), (99818, 10835), (100301, 10938), (103259, 6711), (106003, 7485), (108734, 7185), (111337, 6553), (111816, 7313),
    (114703, 6743), (115137, 11893), (119630, 8916), (125877, 10937), (126430, 14102)]]

set_option maxRecDepth 4096 in
private def certificatePart_1 : List (List (ℕ × ℕ)) := [
  [
    (8620, 11353), (9678, 1), (13521, 7857), (14328, 7409), (16789, 1), (26060, 15645), (29071, 14994), (29538, 3),
    (39525, 10582), (45782, 11352), (49347, 7381), (53329, 8759), (55832, 11061), (58014, 7194), (59783, 4), (62016, 7864),
    (62670, 8919), (63120, 7089), (65798, 2), (65878, 12189), (68284, 7669), (77854, 8338), (78372, 6903), (84750, 7865),
    (89077, 6551), (96760, 13747), (97978, 7323), (98589, 7415), (103636, 7858), (104024, 6905), (104645, 1), (106077, 1),
    (108534, 10552), (112509, 7314), (119898, 13265), (121667, 11825), (122291, 8340), (124266, 7994), (125672, 15954), (129110, 1)],
  [
    (6312, 6557), (10789, 9148), (12763, 8057), (13894, 1), (15499, 7858), (23116, 10099), (29674, 7665), (42068, 10262),
    (42303, 13274), (45203, 8762), (46987, 14582), (48861, 13430), (53088, 11830), (53611, 12119), (53918, 10557), (56128, 9913),
    (57699, 14871), (58142, 6749), (61687, 7032), (79973, 12594), (82947, 8665), (85981, 8147), (89287, 7091), (91406, 6551),
    (92331, 1), (104398, 7665), (107655, 9239), (112057, 13757), (115375, 8057), (118051, 7418), (125607, 2), (125980, 8661),
    (126267, 8344)],
  [
    (969, 12380), (3522, 1), (11290, 7091), (16221, 9115), (17279, 6717), (18457, 10459), (19337, 9495), (29691, 11068),
    (30422, 4), (36047, 10837), (43785, 7028), (47995, 7194), (63507, 1), (64680, 9397), (68014, 8380), (68819, 7100),
    (78689, 1), (88854, 7194), (89634, 8052), (93465, 10264), (93972, 6548), (95231, 2), (96166, 8156), (103122, 8916),
    (107527, 7026), (108403, 6711), (117067, 11897), (120058, 11645), (120823, 6933), (124349, 11228), (125057, 7386), (125582, 6711)],
  [
    (9675, 12955), (14000, 1), (15852, 12028), (28174, 1), (33401, 13821), (34631, 7482), (40980, 15634), (44414, 6741),
    (61586, 7993), (64072, 7414), (73969, 7028), (76024, 14202), (99506, 7994), (105608, 1), (111480, 11226), (112193, 9242),
    (113759, 10777), (119444, 7192), (125315, 12987)],
  [
    (3378, 9394), (4646, 9719), (8880, 6556), (9443, 6711), (11902, 7318), (12078, 2), (12873, 9240), (15504, 8156),
    (17841, 15158), (18400, 7030), (27266, 14712), (31491, 7986), (34092, 1), (47775, 2), (52422, 10461), (52996, 9875),
    (55752, 7473), (76603, 15480), (77257, 10775), (90993, 10289), (98124, 7484), (99432, 7991), (104169, 9626), (112197, 7864),
    (113761, 9138), (118769, 6551), (124308, 1), (124342, 10109), (126948, 11898), (127540, 13277), (127850, 6909), (127880, 7093),
    (128553, 7795), (128659, 9011)],
  [
    (2795, 8374), (8339, 6934), (20972, 7033), (28918, 9012), (30730, 7032), (35994, 14195), (39500, 1), (39871, 1),
    (44974, 1), (53588, 1), (76730, 8381), (79877, 11061), (84501, 1), (86119, 7030), (93150, 11891), (96363, 6905),
    (98640, 6707), (100358, 9402), (107638, 6706), (114073, 7314), (121153, 15480), (128081, 13751), (130134, 11639)],
  [
    (5426, 6905), (8544, 7480), (11690, 7100), (12673, 14711), (14692, 7985), (23574, 9495), (37565, 6710), (38462, 1),
    (52693, 6740), (55096, 13747), (56533, 7185), (64277, 1), (76044, 7411), (79164, 15483), (80186, 7027), (82716, 7860),
    (85713, 7478), (93028, 10589), (94082, 9723), (97058, 6901), (97540, 8370), (98225, 9722), (101068, 7869), (110774, 7033),
    (111129, 7419), (111849, 7865), (112968, 9810), (118494, 7795), (122886, 9883), (124695, 9140), (125637, 11645), (127811, 9399),
    (130126, 15156)],
  [
    (143, 8155), (4545, 12605), (5503, 14103), (6020, 11217), (6409, 10355), (8838, 5), (18228, 7036), (20058, 7996),
    (29479, 2), (30783, 1), (31890, 6746), (32470, 12378), (33665, 7864), (33812, 7990), (36490, 8147), (40935, 7476),
    (48167, 1), (50717, 13240), (59059, 7193), (60435, 7382), (72548, 10546), (73977, 9017), (74352, 7666), (76140, 8347),
    (77313, 9233), (77890, 9233), (80391, 6713), (80768, 7189), (82460, 1), (82856, 7193), (82971, 7799), (87481, 7385),
    (89050, 10773), (89342, 12023), (91831, 2), (96974, 9906), (98564, 1), (108070, 8376), (110865, 7319), (116799, 6708),
    (119002, 9397), (120775, 2), (121350, 7480), (125636, 7095), (128263, 13437)],
  [
    (1112, 7313), (1540, 2), (3095, 7387), (13311, 1), (16638, 7665), (20019, 7988), (21335, 7801), (23292, 2),
    (27463, 15002), (35171, 1), (35838, 9149), (36793, 9237), (37317, 7675), (39956, 9489), (40945, 11507), (42745, 1),
    (45233, 7320), (47798, 7380), (54718, 6707), (57884, 9107), (58283, 11067), (59891, 7378), (60323, 6932), (74588, 7035),
    (75362, 8375), (77111, 12989), (77450, 11644), (79985, 7029), (80816, 10355), (82529, 9909), (86151, 1), (86558, 14522),
    (87937, 7191), (88749, 7867), (103854, 8342), (108127, 7665), (109907, 1), (110209, 15538), (110344, 12598), (113355, 6941),
    (113889, 15740), (115331, 9620), (117212, 6709), (120142, 9916), (120922, 12760), (122911, 6711), (123886, 7316), (126561, 1),
    (128998, 6742)],
  [
    (3633, 9593), (10014, 9597), (29714, 2), (31210, 15964), (33042, 7671), (36241, 13241), (40708, 12179), (49436, 6909),
    (54569, 1), (54599, 7484), (63949, 6749), (65950, 15479), (66760, 11065), (67886, 7091), (72510, 7669), (72562, 1),
    (76796, 14716), (79644, 12029), (79732, 7192), (86977, 9714), (96494, 10259), (111357, 9715), (116409, 1), (125849, 1),
    (125938, 8145), (128691, 1), (130173, 6931)],
  [
    (7758, 7485), (10897, 1), (22708, 9395), (22891, 7864), (24992, 4), (26702, 12312), (27204, 13718), (29836, 15477),
    (31757, 1), (31844, 6742), (36906, 10935), (42258, 15062), (45039, 6749), (50246, 13148), (52262, 12378), (54016, 7993),
    (54202, 2), (56624, 14107), (60744, 9148), (62250, 1), (62748, 7319), (73168, 11224), (73741, 6714), (74592, 7482),
    (76096, 7478), (81766, 7473), (91171, 6740), (92300, 7676), (102055, 13649), (104506, 10834), (106190, 8760), (106493, 1),
    (114975, 7418), (116933, 9623), (118219, 1), (124730, 7473)],
  [
    (8528, 8151), (9349, 9718), (18348, 1), (23612, 7032), (38315, 6551), (42429, 10581), (45199, 7995), (49319, 10265),
    (51642, 3), (53684, 8376), (58654, 1), (69602, 7997), (72714, 6554), (77043, 7089), (78357, 6553), (86413, 8371),
    (94429, 7675), (96827, 7864), (99585, 10105), (100690, 7672), (104917, 6929), (111175, 12312), (111290, 2), (112394, 7320),
    (117272, 14200), (117364, 6710)]]

set_option maxRecDepth 4096 in
private def certificatePart_2 : List (List (ℕ × ℕ)) := [
  [
    (9078, 1), (9893, 6900), (10120, 8664), (13762, 7484), (14332, 11837), (17717, 7860), (19011, 2), (20526, 7989),
    (21081, 11224), (21860, 13175), (22713, 7025), (24004, 9878), (26050, 7675), (28035, 1), (29793, 7474), (33035, 2),
    (33320, 4), (35961, 11062), (36654, 12764), (37562, 6743), (38506, 11734), (38719, 9395), (40455, 7987), (41283, 6741),
    (48689, 7410), (59676, 8343), (60086, 8765), (71224, 7479), (77881, 13277), (83207, 6938), (86357, 5), (87364, 7028),
    (94307, 9917), (94360, 1), (110361, 11356), (111219, 7476), (113252, 11643), (118112, 7475), (118431, 7666), (124808, 8918),
    (126730, 6930), (127861, 10588), (127993, 6550)],
  [
    (282, 11512), (646, 7795), (6707, 7031), (9373, 6705), (9504, 9911), (10093, 6938), (13969, 7411), (16980, 9915),
    (21322, 6937), (33890, 1), (36003, 15636), (36396, 8378), (37569, 8759), (40846, 6556), (44151, 9239), (54327, 13725),
    (55995, 6548), (56038, 7097), (62136, 8054), (65652, 10834), (65883, 10261), (68715, 8764), (71945, 13265), (77880, 7869),
    (90605, 9009), (90611, 7479), (94848, 2), (95272, 7319), (99830, 8060), (100876, 6741), (107467, 10837), (108734, 6710),
    (109321, 6711), (114725, 9818), (117973, 7864), (120242, 6741)],
  [
    (6431, 9106), (6439, 9019), (7714, 7418), (8386, 14105), (12652, 9013), (12848, 6550), (13700, 6931), (16465, 10268),
    (16873, 7862), (17901, 13266), (22736, 14523), (24325, 4), (30827, 9817), (33048, 13271), (37435, 7475), (45208, 1),
    (47671, 7384), (54532, 1), (65536, 7325), (82673, 10554), (85845, 1), (86019, 6908), (97072, 13725), (100139, 3),
    (101211, 10773), (104987, 7857), (116782, 7322)],
  [
    (1797, 10105), (4554, 2), (6063, 9880), (6735, 7666), (12931, 6929), (13410, 7101), (14518, 9137), (19486, 6903),
    (25366, 9816), (29512, 13819), (38003, 7797), (43613, 14104), (46856, 15864), (58045, 8152), (61208, 7418), (67358, 1),
    (69963, 7666), (77536, 9401), (80215, 1), (93469, 6929), (101205, 7090), (102159, 9723), (103140, 6741), (103148, 7805),
    (108737, 7186), (109854, 15159), (111317, 9239), (115535, 9018), (116320, 6740), (120166, 1), (125801, 9398)],
  [
    (1206, 9238), (2894, 8372), (4194, 7317), (4672, 11356), (12614, 6941), (12995, 7192), (13650, 7675), (19917, 9),
    (24277, 9912), (33016, 7037), (38671, 1), (41893, 1), (41925, 7410), (46078, 10268), (46815, 9913), (49205, 15729),
    (50916, 11896), (53241, 5), (56866, 8345), (62402, 9395), (64756, 9626), (64771, 12380), (68136, 6931), (70230, 6938),
    (73909, 9875), (76895, 1), (77302, 7479), (78599, 7033), (84648, 14521), (84882, 1), (90741, 9620), (98104, 8916),
    (99851, 9493), (100105, 15005), (110653, 6900), (112198, 8918), (118688, 7866), (119037, 8341), (120112, 10460), (125919, 6748),
    (130558, 1)],
  [
    (986, 6941), (3247, 6907), (5483, 9236), (6208, 2), (6235, 6717), (9854, 12124), (10400, 6705), (14714, 3),
    (18432, 6740), (29011, 7025), (33141, 1), (36203, 8760), (36226, 9588), (38182, 6545), (57231, 10551), (72419, 7987),
    (73924, 11060), (74229, 9717), (75766, 11221), (83694, 13239), (87788, 7036), (90175, 8922), (92343, 6715), (95221, 7676),
    (95470, 7315), (99122, 8917), (101830, 13241), (102393, 6553), (104125, 6939), (106321, 9234), (115539, 8764), (118425, 7316),
    (124569, 10549), (125643, 7479), (125866, 9910), (128541, 14107), (129660, 7028), (130465, 1)],
  [
    (7499, 8153), (7833, 8372), (11270, 9140), (14190, 10295), (14236, 15869), (21180, 8763), (31265, 7478), (32141, 1),
    (32224, 7866), (33326, 7095), (33709, 9019), (35446, 10299), (35507, 9622), (37508, 7027), (42872, 9237), (43096, 5),
    (45301, 9149), (52407, 9235), (57088, 12307), (58881, 7411), (59779, 9148), (61627, 7992), (67845, 8055), (73867, 1),
    (75624, 6554), (97097, 4), (98442, 11221), (101154, 6747), (105403, 2), (106523, 7995), (107630, 5), (109682, 9144),
    (112161, 14716), (114918, 7190), (122239, 6711), (122736, 9714)],
  [
    (226, 6933), (2920, 7190), (4303, 10940), (7847, 6550), (14100, 7319), (14378, 8343), (17732, 1), (33193, 14108),
    (33583, 13147), (41025, 1), (50647, 7026), (51231, 8761), (62363, 14705), (63203, 11733), (75367, 14868), (76467, 6939),
    (77808, 8055), (79661, 7667), (84432, 7796), (84517, 9597), (91148, 7480), (92102, 7383), (97778, 6743), (98096, 11836),
    (98850, 7028), (102675, 9819), (105682, 8918), (111316, 8157), (111462, 3), (113101, 1), (114307, 7988), (116887, 8373),
    (118958, 8763), (120164, 7858), (122030, 12377), (126251, 2), (127524, 8920), (127646, 12118)],
  [
    (2275, 12987), (7682, 7187), (14451, 7675), (19641, 8663), (21182, 8056), (23267, 8148), (25501, 13181), (28226, 10097),
    (28300, 8921), (28955, 7099), (31014, 6897), (37202, 8052), (40018, 12185), (44962, 6934), (47034, 7031), (47440, 11830),
    (49207, 5), (55445, 8377), (59012, 7803), (60129, 1), (64497, 1), (70160, 9139), (76098, 7318), (76382, 7316),
    (84197, 14715), (85156, 14101), (93477, 7988), (95887, 7377), (97284, 7667), (98782, 14100), (99704, 7482), (101624, 10940),
    (109246, 6738), (111833, 8148), (114241, 7669), (114545, 8153), (117259, 10934), (117550, 9112), (118448, 2), (123188, 7805),
    (128148, 7388)],
  [
    (2136, 7797), (7458, 7418), (13842, 7193), (14878, 7673), (16550, 7031), (16765, 7867), (16978, 9141), (23703, 7412),
    (25960, 12308), (34514, 6741), (34573, 9589), (37588, 8376), (38815, 15643), (40401, 7388), (41763, 2), (44708, 7093),
    (53336, 14577), (57191, 9586), (67026, 6935), (72206, 14200), (73721, 7867), (74920, 9819), (75674, 3), (77911, 8759),
    (87199, 7669), (91032, 7313), (102946, 6551), (105077, 11516), (105954, 7316), (109686, 7100), (116007, 7857), (122658, 14995),
    (124600, 10455), (125832, 13756), (129695, 7322), (130653, 15643)],
  [
    (5748, 7189), (26594, 1), (28614, 6740), (32610, 6905), (34962, 2), (36831, 11515), (51457, 7031), (65598, 1),
    (68881, 9013), (69438, 9148), (78277, 10457), (81287, 7097), (81342, 1), (83040, 13272), (88318, 13143), (92150, 12977),
    (94733, 2), (96820, 14705), (102185, 12023), (109261, 12376), (109814, 7196), (110525, 7097), (115126, 8762)],
  [
    (8221, 8658), (9270, 8346), (12583, 5), (13388, 9622), (14477, 12593), (24060, 7665), (25170, 8924), (28360, 6739),
    (30179, 8915), (31035, 7384), (36491, 7389), (36795, 11739), (41495, 1), (53844, 13147), (58874, 6907), (65919, 15543),
    (78844, 6714), (79048, 9244), (85527, 8150), (87574, 2), (91806, 9107), (93273, 7316), (96137, 12373), (97293, 7388),
    (109617, 10580), (123658, 1), (128695, 13425)]]

set_option maxRecDepth 4096 in
private def certificatePart_3 : List (List (ℕ × ℕ)) := [
  [
    (298, 7474), (1294, 1), (1490, 9238), (1492, 8663), (9615, 10261), (15441, 7862), (16607, 9141), (18365, 1),
    (24349, 7197), (25208, 9722), (27156, 1), (30635, 7197), (30907, 6908), (35501, 6709), (49021, 15736), (53173, 8153),
    (54786, 1), (55244, 7985), (57140, 7479), (59490, 1), (70225, 1), (76288, 6929), (84954, 7318), (94150, 7413),
    (104573, 6707), (108047, 8061), (108306, 12955), (108582, 6739)],
  [
    (6456, 12373), (8443, 13275), (10016, 3), (10776, 6908), (11994, 6904), (18136, 8344), (18925, 6907), (18977, 7319),
    (33725, 14037), (40888, 10834), (42880, 1), (44555, 12180), (47787, 8924), (50487, 4), (50618, 6901), (53985, 1),
    (57001, 1), (62257, 14518), (69273, 6941), (75264, 14525), (85689, 9618), (88524, 2), (93398, 12602), (104151, 9399),
    (105958, 6742), (111906, 12118), (112750, 8157), (116741, 6741)],
  [
    (6457, 9877), (6588, 4), (7791, 7035), (10137, 2), (19046, 1), (22491, 7417), (23228, 7092), (31100, 7414),
    (31829, 7026), (34046, 9880), (41338, 8347), (42266, 6545), (43977, 1), (44713, 9617), (45486, 10930), (45514, 9238),
    (47573, 11645), (54416, 10557), (55114, 1), (60737, 9618), (69558, 7665), (70637, 7196), (76791, 7667), (85807, 2),
    (87522, 1), (87540, 6748), (92031, 8379), (92326, 10845), (96441, 11897), (106661, 5), (109833, 9018), (112536, 8345),
    (115466, 2), (122653, 11065), (124163, 6743), (129008, 9499), (130020, 3)],
  [
    (3243, 10292), (6699, 9403), (15999, 8758), (17258, 7384), (18209, 7192), (20640, 7031), (20950, 9592), (21873, 7865),
    (36297, 1), (36540, 13276), (39921, 6738), (41552, 7997), (42555, 7378), (46972, 7027), (48868, 1), (57485, 9725),
    (61993, 1), (63197, 8920), (66793, 9241), (72749, 9720), (78640, 1), (80999, 8054), (85024, 2), (89808, 15153),
    (91514, 7992), (93571, 9233), (102979, 7187), (103524, 1), (104609, 6932), (106566, 7388), (113640, 12957), (115043, 9141),
    (116090, 6744), (116679, 14866), (124697, 1), (130705, 10457)],
  [
    (4885, 7034), (6450, 13816), (8259, 14135), (9988, 15062), (12029, 13719), (13839, 10844), (18621, 9395), (21544, 7473),
    (27181, 11512), (27257, 9019), (32396, 11890), (33275, 1), (34969, 9490), (36579, 9018), (37683, 6547), (39089, 6746),
    (39250, 6548), (45793, 10361), (47090, 6547), (49823, 8758), (57631, 12180), (59375, 6937), (61254, 1), (67338, 7474),
    (67921, 7409), (71640, 13432), (75090, 2), (76167, 3), (82733, 8369), (88596, 1), (93783, 10461), (98017, 2),
    (102051, 7994), (103656, 9715), (106614, 9489), (107863, 8660), (109071, 8058), (118671, 1), (119579, 8757), (130640, 10588)],
  [
    (3076, 7477), (8920, 12189), (16330, 7667), (17603, 2), (26622, 9021), (38367, 9617), (41362, 1), (45410, 2),
    (50033, 13179), (51202, 11351), (72821, 7670), (79429, 2), (82417, 7674), (92265, 7089), (98331, 12604), (100079, 7480),
    (103733, 9494), (109581, 8339), (111577, 1), (111997, 6548), (118421, 7668), (123887, 7803), (124613, 13143), (127820, 11219),
    (129269, 10100)],
  [
    (16457, 2), (22483, 8346), (25642, 6931), (26796, 11225), (30798, 9496), (37743, 9403), (40687, 13175), (42056, 7482),
    (45415, 1), (46379, 10097), (48553, 10452), (51348, 1), (68449, 7090), (73469, 7665), (74438, 6898), (77262, 7388),
    (81523, 6713), (83993, 10456), (86659, 11829), (88777, 7995), (89176, 6905), (100868, 1), (118054, 1), (123816, 2),
    (128099, 7858)],
  [
    (153, 5), (11791, 7480), (12740, 9019), (16075, 14045), (18504, 1), (27501, 7800), (32399, 10938), (32651, 8053),
    (33511, 11069), (33613, 10292), (36285, 10769), (36578, 6936), (37385, 7476), (39483, 1), (40616, 8661), (42031, 7674),
    (43708, 1), (48369, 6901), (51280, 5), (52305, 7673), (59890, 12025), (66340, 6939), (69698, 11895), (71146, 13271),
    (76098, 7092), (76813, 7320), (76827, 9107), (78857, 2), (78877, 6552), (88673, 2), (90871, 15153), (92014, 7314),
    (94399, 8374), (98660, 9620), (102722, 6), (104930, 6551), (109924, 10100), (114912, 9820), (118247, 10099), (119469, 1),
    (125465, 7861), (129296, 8061)],
  [
    (3281, 10360), (7275, 7027), (7702, 9139), (11443, 12378), (13700, 6709), (16586, 1), (20495, 7322), (22761, 7097),
    (23825, 12953), (25123, 9821), (30129, 6937), (32856, 9873), (42961, 14100), (43035, 6738), (44393, 6555), (45082, 1),
    (46678, 8049), (47520, 12598), (52820, 6546), (56894, 2), (58054, 7416), (66375, 1), (69302, 6908), (69612, 7671),
    (72545, 9590), (80203, 1), (87365, 8371), (88007, 7098), (91141, 1), (93708, 12985), (95346, 10293), (105308, 7035),
    (110159, 7385), (112431, 6902), (120780, 9141), (121751, 9145), (121999, 9404), (123507, 7323), (124602, 12181), (127036, 9137)],
  [
    (1299, 8341), (2659, 7860), (4907, 8152), (7440, 9724), (10881, 7410), (11828, 7475), (13925, 6941), (16010, 14518),
    (16999, 9818), (19226, 10261), (19696, 2), (19942, 9402), (20299, 1), (20535, 9719), (28280, 8925), (28439, 7988),
    (28531, 11355), (30903, 1), (33351, 12948), (33674, 13745), (38937, 3), (47547, 15481), (47841, 8373), (50506, 1),
    (50624, 7185), (51181, 15547), (54133, 11351), (54255, 6743), (60239, 1), (63619, 10780), (69770, 2), (79231, 3),
    (85213, 6907), (86025, 7474), (95486, 12754), (98234, 7188), (98804, 6901), (103560, 7098), (114220, 2), (125776, 7475)],
  [
    (1593, 3), (10216, 9911), (22235, 6555), (28910, 9816), (32589, 10938), (39779, 9627), (47059, 4), (50120, 14136),
    (50410, 15862), (50511, 14134), (60226, 8663), (63297, 6545), (64378, 11731), (66519, 12980), (72247, 7484), (80299, 7385),
    (94951, 6552), (96216, 6906), (105991, 6709), (106755, 12753), (111003, 10262), (112367, 12118), (114646, 7026), (115097, 9914),
    (115248, 9115), (117232, 7474), (122226, 11892), (124757, 11510), (125827, 9620)],
  [
    (4297, 15251), (6577, 8343), (9566, 12369), (11965, 6714), (13200, 10097), (17698, 10358), (18098, 7321), (31922, 6740),
    (33728, 8157), (35810, 9915), (36888, 8925), (37421, 8764), (41239, 6897), (43761, 1), (47298, 15548), (51190, 6941),
    (52284, 2), (55566, 3), (62318, 7383), (67397, 1), (73973, 10259), (75335, 6905), (76279, 6552), (77497, 10267),
    (83293, 9137), (87029, 15633), (88215, 7032), (89213, 8340), (91210, 8657), (91787, 13745), (96099, 8052), (98802, 11638),
    (109678, 6741), (113349, 8337), (121477, 2)]]

set_option maxRecDepth 4096 in
private def certificatePart_4 : List (List (ℕ × ℕ)) := [
  [
    (10218, 7420), (14095, 6935), (15899, 8343), (17203, 7033), (23189, 9810), (27429, 15069), (27907, 9619), (34139, 2),
    (38116, 12956), (48974, 7313), (51664, 6557), (53861, 1), (66315, 15485), (76172, 9116), (84369, 9621), (86608, 8755),
    (91979, 3), (94152, 2), (97418, 2), (99824, 8753), (101820, 6900), (104744, 6709), (112355, 7190), (118457, 6897),
    (119837, 15259), (121212, 7025), (126403, 7677), (127261, 9591), (128390, 12020), (128708, 9725)],
  [
    (2463, 12019), (5452, 7388), (7990, 2), (21636, 10292), (25233, 14034), (27241, 10769), (28260, 9809), (30797, 10300),
    (33987, 1), (39599, 10547), (41758, 7313), (48667, 9139), (53626, 1), (64237, 1), (64800, 8913), (67150, 14040),
    (68211, 6905), (68257, 14199), (68793, 11643), (72931, 8342), (75449, 8340), (76107, 2), (78186, 2), (84015, 7325),
    (93065, 12309), (100281, 15739), (101926, 7473), (103834, 10580), (104350, 8339), (108607, 2), (112142, 12376), (120565, 7860),
    (123908, 7197)],
  [
    (1762, 9108), (7533, 9908), (11242, 11222), (13736, 13431), (14783, 6552), (16126, 7379), (16370, 2), (17808, 10583),
    (20551, 7474), (24601, 7484), (29185, 9876), (30985, 6739), (33712, 14877), (39517, 8053), (40471, 8375), (41654, 6551),
    (42394, 4), (64315, 8152), (64329, 6743), (70433, 13139), (72540, 10937), (73444, 7412), (98209, 15249), (102540, 7863),
    (104501, 12756), (110774, 1), (111171, 6930), (112678, 8379), (117690, 6545), (122888, 10259)],
  [
    (2219, 7477), (6175, 13753), (14151, 7989), (15509, 7420), (16319, 1), (23659, 12380), (30109, 7381), (30739, 7197),
    (32567, 7858), (35546, 6744), (41093, 1), (42202, 8340), (45102, 4), (48843, 11896), (49643, 6548), (50170, 6938),
    (53271, 14999), (56549, 7666), (61953, 7025), (64110, 7410), (65096, 7986), (67622, 1), (73073, 10455), (77624, 9917),
    (83779, 12189), (83979, 1), (87177, 9875), (87894, 8925), (93699, 6710), (104270, 8052), (107218, 12981), (114661, 9811),
    (115444, 11510), (115655, 6711), (115906, 6710), (121636, 6737), (124874, 6552)],
  [
    (11380, 6546), (13490, 8658), (16854, 4), (18339, 7097), (19956, 1), (20386, 8153), (23528, 9014), (33678, 7480),
    (35467, 7800), (36134, 7673), (46282, 12762), (52320, 12378), (53242, 7668), (54763, 9398), (55028, 1), (57797, 1),
    (59484, 7026), (62116, 1), (62391, 8369), (67194, 7098), (67778, 10775), (69895, 6715), (71124, 12603), (77114, 6931),
    (80313, 10582), (85461, 9498), (85785, 2), (91608, 1), (95974, 6557), (108663, 12594), (110316, 6), (114031, 10298),
    (117108, 9720), (123610, 9880)],
  [
    (732, 7988), (6740, 1), (7366, 7387), (10453, 8661), (10858, 7667), (12020, 7186), (18678, 7417), (20972, 7996),
    (22619, 6749), (24394, 13242), (25114, 7319), (31777, 10295), (33685, 4), (34404, 11894), (53388, 11226), (58375, 9493),
    (58945, 7321), (63039, 2), (64889, 12761), (72594, 6551), (74370, 8056), (74587, 12181), (80685, 3), (82802, 7864),
    (91246, 6716), (100005, 8154), (102660, 6555), (102892, 1), (113349, 7674), (121016, 8915)],
  [
    (1398, 2), (8121, 13655), (11332, 9884), (13043, 11731), (16738, 6550), (17245, 12989), (18170, 7315), (34532, 1),
    (35130, 1), (36883, 7804), (37229, 13816), (45135, 3), (55969, 6935), (57161, 7800), (66084, 6551), (73303, 10843),
    (75592, 2), (78708, 6900), (81636, 6549), (86699, 9109), (87463, 6901), (87525, 8346), (94042, 7994), (98205, 8149),
    (101764, 13752), (104591, 1), (114450, 8377), (116228, 1), (120848, 1), (127448, 6740), (128197, 10106)],
  [
    (12089, 6555), (15447, 7479), (16479, 1), (24356, 12186), (24627, 6941), (25285, 10579), (31749, 3), (40278, 9239),
    (42216, 2), (45039, 3), (45824, 6742), (46798, 3), (52960, 2), (53396, 2), (54363, 8149), (59079, 7034),
    (68487, 4), (73869, 6746), (74414, 14587), (90338, 7413), (96651, 12186), (110482, 7794), (113352, 6738), (125640, 2),
    (128699, 8155)],
  [
    (1325, 7417), (5471, 11508), (6000, 4), (6226, 7801), (7155, 9495), (8705, 2), (17684, 2), (19797, 7096),
    (20210, 8757), (25220, 7185), (25872, 6902), (29240, 12982), (35892, 6937), (39562, 7100), (47859, 1), (57324, 15161),
    (57458, 9110), (62393, 6745), (65718, 7997), (73456, 6899), (81807, 7863), (86197, 7474), (87149, 11221), (94676, 9629),
    (95814, 7316), (100245, 11736), (100476, 8661), (102231, 7794), (102391, 4), (104385, 7859), (105036, 7029), (108088, 10929),
    (108265, 7321), (112244, 4), (113218, 6930), (113444, 2), (114674, 8378), (115513, 2), (118260, 12024), (120915, 6549)],
  [
    (2786, 7799), (4238, 1), (11865, 1), (17284, 8), (18390, 9495), (30281, 9112), (31651, 11835), (34457, 9393),
    (35318, 7416), (35440, 2), (36775, 7192), (45165, 8374), (46803, 2), (48919, 6552), (50781, 7414), (51744, 9586),
    (52871, 7028), (58218, 7089), (58624, 6907), (66302, 2), (72904, 6711), (78515, 8344), (80454, 7670), (97570, 10940),
    (104514, 7379), (106184, 7035), (106687, 9884), (108646, 7794), (113462, 8755), (114678, 7865), (117900, 8668), (121483, 1),
    (122249, 7032), (126222, 10550)],
  [
    (2322, 10776), (5637, 9108), (7230, 9724), (8425, 1), (10843, 7997), (14449, 11229), (36578, 1), (40887, 15481),
    (46554, 12954), (46883, 10545), (54739, 1), (55049, 7799), (61325, 7857), (63736, 7089), (66419, 7415), (68404, 10836),
    (70710, 3), (73570, 10546), (74485, 9233), (75036, 13277), (98611, 14875), (108636, 9588), (113927, 9817), (116345, 2),
    (120807, 2), (124249, 8147), (125332, 8061), (126778, 6738)],
  [
    (220, 14586), (7361, 6737), (10052, 10265), (13235, 3), (14779, 2), (20137, 7100), (27544, 13747), (27809, 7035),
    (39294, 9588), (41746, 7677), (42249, 10102), (42624, 6739), (48679, 10545), (50426, 8381), (51821, 10772), (54748, 7385),
    (57151, 9240), (57583, 11515), (62694, 6939), (71618, 9725), (71889, 7990), (84837, 7315), (85148, 10459), (86171, 7196),
    (88374, 7794), (90722, 13816), (95478, 7805), (96130, 11828), (100327, 11829), (105442, 6748), (115880, 12312), (123465, 14708),
    (123752, 9235), (124810, 3), (126682, 7671)]]

set_option maxRecDepth 4096 in
private def certificatePart_5 : List (List (ℕ × ℕ)) := [
  [
    (2853, 9498), (4016, 6738), (17587, 2), (24588, 1), (25056, 7316), (26896, 7419), (34593, 9011), (36907, 7666),
    (37044, 3), (44730, 6554), (45462, 10845), (49057, 9138), (50389, 1), (59653, 7193), (63001, 2), (64450, 7802),
    (68371, 6545), (69455, 15156), (71509, 7197), (77413, 1), (81205, 7193), (84941, 3), (99742, 8763), (101685, 9912),
    (103900, 10931), (108528, 10354), (115113, 15069), (119533, 8149), (126914, 6941), (127125, 13148), (127211, 9594)],
  [
    (9627, 7798), (17434, 1), (21927, 1), (32137, 7188), (35788, 4), (41244, 3), (46156, 8758), (46812, 7095),
    (49887, 11356), (60942, 3), (63272, 2), (64672, 7478), (67892, 7666), (69634, 9245), (70226, 8376), (75446, 2),
    (76201, 11226), (77928, 1), (80886, 2), (87609, 8338), (89355, 15636), (90842, 1), (112636, 7191), (115437, 12981),
    (123638, 7034), (128209, 9720)],
  [
    (789, 2), (937, 7413), (3359, 7033), (3892, 11509), (9942, 2), (22592, 6904), (26064, 6545), (29924, 6905),
    (31867, 14579), (42360, 3), (53129, 9619), (53987, 12188), (61117, 1), (61813, 6904), (67420, 1), (71002, 6737),
    (71174, 7412), (73812, 7094), (81193, 7985), (97159, 7325), (100123, 6715), (100159, 7318), (106686, 6739), (112358, 11228),
    (118356, 13171), (125431, 8157), (127161, 8924), (128571, 9591), (128738, 15732), (128768, 11837), (130133, 7794)],
  [
    (17370, 8153), (21778, 6746), (24246, 8753), (29796, 6708), (33729, 9882), (35778, 9011), (36150, 9817), (39465, 13427),
    (46761, 15964), (48603, 14876), (49530, 14099), (49639, 10547), (61876, 6940), (62002, 8664), (75649, 1), (75808, 1),
    (91814, 9879), (92044, 7805), (92118, 9912), (106809, 11061), (108539, 8380), (110071, 7323), (113209, 8668), (121187, 9148),
    (122730, 7), (127621, 9112), (129933, 2)],
  [
    (1422, 8376), (4664, 9401), (5529, 6746), (5736, 7668), (6845, 10360), (11015, 7795), (15242, 8759), (21147, 12113),
    (24384, 4), (26975, 7098), (27307, 1), (33831, 8152), (35733, 9905), (40374, 7191), (41893, 7868), (47114, 14525),
    (48856, 7797), (49374, 12180), (51586, 7031), (60650, 7093), (60719, 10937), (62902, 8916), (63555, 7381), (65661, 7482),
    (75614, 11894), (78403, 7378), (81844, 12603), (83189, 6905), (84702, 2), (88445, 9143), (89989, 7484), (99737, 11349),
    (105130, 8151), (109355, 9494), (110456, 8154), (111569, 9626), (119330, 9816), (123013, 7380), (124032, 2)],
  [
    (1118, 1), (3846, 1), (11146, 8339), (11252, 7416), (17260, 13176), (30674, 10839), (34897, 7796), (37872, 9148),
    (43372, 7026), (51557, 7420), (54607, 10265), (55508, 1), (59204, 13716), (60237, 6715), (64193, 7988), (72138, 1),
    (78524, 1), (82602, 6713), (87944, 9137), (88210, 7668), (92259, 9113), (93987, 1), (95692, 7990), (96651, 2),
    (103372, 6740), (103998, 7323), (107346, 6705), (108083, 1), (108984, 1), (112338, 6546), (113864, 7419), (118712, 12178)],
  [
    (2763, 7318), (5749, 6), (6006, 1), (11315, 2), (15547, 12310), (22126, 9879), (30879, 7671), (38413, 6708),
    (38501, 1), (46227, 1), (51773, 4), (52592, 7025), (62309, 9883), (67933, 6937), (68070, 6934), (77229, 6940),
    (79483, 7420), (84200, 7025), (95997, 7990), (103301, 12951), (103474, 9243), (108814, 12594), (109911, 1), (110000, 12763),
    (110257, 9401), (111765, 7383), (119886, 1), (120442, 1), (122814, 7670), (123766, 7314), (130363, 8923)],
  [
    (5038, 7), (6558, 6707), (6868, 6904), (6965, 9880), (8456, 12753), (10053, 7477), (10637, 9141), (13664, 1),
    (21359, 1), (22121, 13433), (25104, 10269), (32316, 6706), (37971, 9884), (40489, 7794), (41369, 6545), (45517, 9819),
    (54742, 7092), (56279, 6548), (62932, 9241), (62977, 6738), (64584, 7997), (70228, 10772), (74750, 7796), (76923, 7025),
    (77128, 7026), (77145, 9019), (77184, 1), (77859, 6929), (78085, 8378), (78756, 13147), (81418, 7314), (87300, 1),
    (99323, 7803), (102387, 7029), (106580, 9401), (108955, 7805), (112833, 6932), (113290, 1), (119845, 7473), (123370, 14517),
    (124495, 10264), (125626, 7673), (126247, 10105), (129631, 2)],
  [
    (9482, 10545), (9508, 7985), (9621, 6), (13597, 9722), (16098, 7383), (23193, 3), (23489, 7091), (26902, 7026),
    (28846, 1), (32294, 2), (32712, 7473), (36623, 9877), (48110, 11827), (52837, 8345), (57394, 8339), (57941, 6552),
    (61319, 7092), (66050, 9141), (76173, 7095), (84954, 13717), (96587, 7479), (100765, 14198), (106143, 11832), (115464, 7191),
    (118747, 8667), (119502, 7027), (119831, 10585), (126251, 9113), (130310, 10262)],
  [
    (3335, 7317), (5967, 12982), (8977, 1), (11327, 6741), (14523, 6548), (14849, 14513), (19429, 1), (21915, 10097),
    (24506, 15478), (24896, 9916), (27680, 6547), (28554, 9016), (32703, 9011), (33571, 14578), (36337, 9394), (39715, 6908),
    (42354, 6940), (46636, 3), (48793, 8056), (49263, 6552), (53899, 7412), (60987, 8347), (64023, 9016), (66283, 6707),
    (69966, 1), (71130, 1), (71146, 9915), (75829, 12950), (78130, 8151), (78932, 8923), (80289, 8371), (84466, 9909),
    (86927, 14109), (87003, 2), (95250, 8370), (96042, 9148), (104713, 1), (110361, 6932), (110900, 7409), (112086, 6553),
    (120336, 9814), (126289, 6705), (127854, 6738)],
  [
    (1508, 10102), (3850, 9910), (4896, 11353), (5418, 10260), (6438, 7387), (13868, 9017), (26034, 8661), (26299, 7316),
    (27595, 6715), (29381, 1), (37389, 7799), (37853, 12313), (42195, 6932), (59101, 8761), (59635, 3), (61856, 3),
    (70655, 8374), (71663, 11354), (72817, 12026), (76872, 7410), (79808, 6742), (80702, 7089), (90363, 10587), (92597, 8764),
    (107844, 7380), (113478, 6711), (118349, 13654), (121709, 7996), (122589, 6554), (127137, 6710), (128418, 10932), (130263, 1),
    (130539, 7480)],
  [
    (4917, 15861), (7684, 7858), (17140, 10361), (17877, 13433), (27204, 7098), (27316, 8669), (29435, 7197), (31238, 9142),
    (36020, 15862), (36451, 6713), (40830, 6555), (45122, 7474), (48336, 9241), (55100, 1), (61958, 9820), (67029, 12602),
    (71236, 1), (71990, 2), (72072, 6936), (79168, 11517), (79810, 11510), (79966, 2), (82635, 2), (82859, 10588),
    (90067, 9585), (92465, 7386), (97916, 12314), (109112, 7190), (119162, 9493), (119224, 8147), (121781, 9624), (122658, 1),
    (126369, 12314), (129403, 6707)]]

set_option maxRecDepth 4096 in
private def certificatePart_6 : List (List (ℕ × ℕ)) := [
  [
    (11, 1), (936, 7185), (6444, 7987), (6777, 9115), (8856, 3), (9122, 8370), (18129, 7804), (20337, 6897),
    (21613, 7321), (31831, 6940), (35640, 14045), (42696, 7318), (43133, 1), (46120, 6706), (47419, 6940), (52445, 7034),
    (53934, 7188), (56424, 9627), (56450, 10552), (68139, 11889), (68917, 2), (70556, 7666), (75173, 7421), (77994, 7416),
    (79581, 6909), (80532, 10554), (80683, 12179), (80952, 7804), (81764, 12305), (86208, 6709), (86838, 8147), (87864, 3),
    (88267, 7798), (89737, 6939), (89768, 1), (90499, 7032), (92054, 9114), (92944, 10843), (94200, 15865), (98292, 14136),
    (98352, 7997), (99145, 7025), (102447, 8924), (111888, 7991), (114502, 9591), (114763, 10589), (129061, 1)],
  [
    (5105, 8658), (13763, 10587), (19330, 7864), (27456, 1), (34393, 10773), (45149, 7321), (45976, 7196), (48319, 8339),
    (48639, 9117), (49086, 7091), (62295, 6935), (63513, 9233), (64820, 11226), (67652, 9586), (69625, 9620), (70034, 3),
    (71241, 6745), (72656, 12755), (74094, 3), (80532, 7674), (81144, 6931), (85572, 11826), (90189, 10456), (91874, 4),
    (102189, 12989), (102543, 8765), (103417, 8753), (105113, 6711), (106223, 7032), (108018, 7325), (109146, 2), (110549, 9394),
    (114856, 6897), (117484, 6904), (118906, 6556), (125008, 11357), (126638, 6747), (130535, 13753)],
  [
    (1815, 9721), (4357, 6742), (15205, 7090), (22521, 7869), (28254, 7379), (28317, 7192), (28862, 1), (31978, 2),
    (35330, 12957), (40443, 1), (43008, 11062), (44054, 13178), (50700, 9911), (57234, 3), (57485, 4), (58832, 13657),
    (77014, 2), (78330, 3), (78842, 2), (78914, 2), (83844, 9590), (87729, 7316), (89959, 1), (94399, 8345),
    (95425, 6938), (98434, 9493), (98747, 1), (99828, 8660), (100057, 7410), (107494, 7), (107522, 6941), (109050, 12374),
    (113490, 7677), (116918, 8921), (124877, 6709)],
  [
    (3909, 7485), (4196, 10449), (7501, 3), (9328, 6554), (9386, 7669), (14400, 8055), (15754, 4), (16317, 6747),
    (16413, 6897), (19507, 6907), (27039, 9401), (32266, 10582), (36486, 14993), (41285, 10547), (49579, 7986), (51073, 1),
    (51827, 7671), (54730, 7185), (58338, 7188), (58364, 1), (62298, 4), (65070, 9588), (66211, 6938), (76811, 8347),
    (77075, 6744), (79188, 6749), (88080, 7320), (89455, 15537), (98529, 11509), (106855, 3), (107456, 9821), (112700, 9724),
    (115861, 12113), (119107, 6707), (125321, 14134), (128312, 7100)],
  [
    (3583, 6939), (6233, 8765), (8484, 10778), (8699, 6746), (12473, 10106), (19573, 14869), (24713, 6937), (35241, 3),
    (35470, 7382), (37914, 6897), (38962, 8344), (40145, 10451), (43996, 9816), (44834, 6940), (45425, 6714), (46863, 8340),
    (53186, 6929), (58592, 11642), (59949, 8147), (64263, 7794), (65689, 7188), (65974, 13272), (69342, 15062), (76544, 10769),
    (77487, 7995), (84099, 7478), (91069, 7313), (92312, 9809), (95537, 14999), (101707, 9500), (102120, 7804), (104383, 6552),
    (106893, 15159), (118440, 8157), (122965, 8347), (127861, 9885), (127887, 10292)],
  [
    (902, 1), (2740, 6904), (4927, 12593), (5327, 7382), (7029, 7992), (13416, 8758), (13709, 8153), (26221, 9718),
    (30989, 7193), (34197, 11218), (36486, 7099), (38373, 10265), (43128, 2), (49227, 9242), (61815, 1), (65980, 8154),
    (75679, 14873), (81743, 6900), (81883, 7189), (82159, 8667), (83739, 14514), (90758, 11507), (91301, 6931), (92354, 1),
    (98690, 7864), (101941, 3), (102649, 9148), (102895, 9400), (110653, 10835), (112559, 8922), (117079, 9243), (117553, 1),
    (119583, 7322), (123096, 2), (124053, 7799), (125173, 9629), (127954, 14577), (129721, 7997), (129841, 7194)],
  [
    (187, 7036), (2709, 1), (2972, 1), (7814, 12604), (8046, 1), (8352, 7797), (29522, 7035), (44591, 13435),
    (52912, 13266), (55495, 1), (55842, 10774), (61438, 12115), (64051, 11739), (70423, 13268), (73230, 6737), (85241, 6749),
    (85833, 8754), (87750, 7676), (104975, 8057), (110297, 8922), (112351, 9620), (117387, 9717), (124560, 1), (130543, 11831)],
  [
    (862, 10771), (3150, 1), (6593, 6929), (7677, 1), (9694, 7097), (12455, 7101), (18974, 4), (19039, 8661),
    (25998, 7483), (26106, 11901), (28604, 1), (35068, 8057), (38066, 12118), (41976, 10365), (46712, 3), (53831, 9725),
    (55752, 1), (56270, 9597), (60620, 7987), (63661, 7384), (63946, 14716), (64423, 7197), (65434, 2), (69595, 7672),
    (69794, 6551), (71795, 7800), (76253, 9913), (76835, 2), (86774, 6899), (86948, 12179), (91445, 11736), (93800, 1),
    (95335, 2), (108939, 10461), (118393, 11825), (124689, 6901), (125266, 7866), (126945, 8665), (126968, 6897), (127696, 1)],
  [
    (1579, 7994), (2822, 9015), (9726, 7092), (10239, 9587), (14625, 7089), (16815, 6707), (18366, 1), (19460, 6905),
    (22819, 9398), (25580, 2), (26039, 7318), (28259, 7863), (31675, 9107), (32592, 9148), (38913, 7669), (39633, 6898),
    (48954, 9906), (52375, 10105), (52939, 14042), (57653, 15065), (57926, 9402), (59858, 10836), (64445, 7995), (68130, 9015),
    (68726, 7025), (70929, 6709), (78429, 6708), (79140, 12952), (79648, 14129), (88319, 2), (89526, 6738), (90945, 7099),
    (102454, 9812), (106115, 12306), (121275, 6737), (128513, 6747), (130183, 9395)],
  [
    (3708, 8061), (4702, 1), (10337, 6715), (11433, 6547), (16250, 7799), (22392, 10578), (32601, 12121), (37110, 5),
    (37245, 6707), (41106, 1), (41456, 6708), (42924, 6712), (45163, 6551), (46773, 8054), (54580, 6549), (74821, 1),
    (78955, 1), (80743, 9626), (84032, 7380), (88556, 9106), (91772, 11505), (93197, 9588), (93980, 1), (96542, 1),
    (102617, 11640), (104434, 6940), (107491, 6932), (115474, 7800), (116937, 11505), (120879, 7314), (121878, 7996), (123866, 1),
    (124297, 9625), (130648, 10451)],
  [
    (4036, 10295), (10304, 2), (21321, 8667), (24589, 6897), (25436, 2), (26395, 9820), (27442, 11737), (29133, 6549),
    (29325, 9400), (35646, 10298), (38296, 4), (55133, 7030), (61367, 1), (70805, 8146), (73901, 7665), (76569, 7032),
    (80203, 13272), (83493, 7033), (84655, 10548), (86977, 8049), (91818, 7190), (106968, 7666), (107697, 8759), (111366, 6742),
    (116789, 9500), (117226, 6740), (119361, 1), (120695, 7416), (122846, 8915)],
  [
    (224, 7863), (1621, 10769), (4457, 3), (4958, 11634), (10587, 1), (16126, 7861), (27423, 6937), (30706, 6930),
    (30712, 1), (43120, 7386), (47069, 11732), (53536, 12987), (53639, 1), (58042, 8925), (62486, 7035), (63877, 11068),
    (69444, 7197), (74711, 7387), (79800, 6749), (79827, 1), (86062, 7099), (88441, 10583), (90209, 6547), (100313, 6905),
    (100574, 6711), (102620, 9910), (104755, 10259), (107237, 11830), (115650, 6929), (121066, 2)]]

set_option maxRecDepth 4096 in
private def certificatePart_7 : List (List (ℕ × ℕ)) := [
  [
    (7779, 1), (10064, 6934), (10654, 7863), (16552, 7383), (25062, 9138), (26281, 2), (32157, 11217), (34446, 9874),
    (46633, 6557), (47125, 6708), (53690, 1), (61061, 8658), (61284, 15157), (75276, 11218), (80367, 7473), (82911, 10839),
    (86130, 7322), (103302, 1), (105844, 10577), (109729, 2), (113823, 7383), (118838, 7989), (129254, 6930)],
  [
    (730, 11645), (2871, 9878), (8747, 14584), (12875, 7412), (13607, 8381), (14067, 2), (14970, 7410), (19199, 9018),
    (33407, 14525), (35585, 1), (41342, 7092), (42846, 8372), (50059, 1), (53233, 1), (55723, 8369), (56288, 13724),
    (57783, 8664), (61633, 12119), (79755, 5), (83161, 10775), (84886, 7476), (87987, 7474), (94661, 9622), (94845, 7098),
    (100529, 7091), (102642, 10261), (103071, 9725), (108623, 7317), (113346, 7412), (115839, 1), (117772, 8922), (118740, 8760)],
  [
    (266, 7475), (3963, 7857), (5428, 13143), (8455, 7415), (8629, 11069), (8747, 2), (11280, 6937), (16978, 7670),
    (18686, 11893), (28670, 7025), (29747, 13658), (36009, 10290), (37914, 7378), (39885, 12381), (41163, 7801), (53843, 7189),
    (57950, 6746), (59455, 6545), (60687, 7418), (67751, 7666), (72128, 7474), (75070, 12947), (77131, 9401), (78595, 7857),
    (79929, 1), (87574, 1), (89140, 8340), (101766, 7385), (105182, 8372), (111770, 9628), (113106, 8340), (114908, 9916),
    (118878, 6715), (120109, 11062), (120160, 9905), (120854, 7188), (121036, 7027), (121318, 13819), (122536, 7473), (126100, 7186),
    (127303, 1), (128812, 1)],
  [
    (2418, 9914), (6323, 12765), (6375, 8376), (8701, 8756), (17048, 7479), (18061, 14033), (20243, 5), (26564, 7325),
    (36347, 15638), (38888, 11349), (45807, 8375), (49480, 2), (54559, 10587), (59416, 6555), (63984, 10845), (67172, 8059),
    (67832, 2), (71869, 7322), (74101, 13173), (86021, 6705), (89579, 7191), (89795, 8342), (91547, 12758), (105496, 8916),
    (108860, 7320), (111049, 9401), (112241, 9402), (115478, 13650), (117303, 10362)],
  [
    (4617, 7097), (6758, 1), (8603, 8661), (8733, 10459), (17772, 6905), (24985, 6746), (26049, 11221), (29037, 9489),
    (29366, 7481), (31387, 10297), (36726, 11356), (46668, 7035), (47881, 6742), (47924, 15003), (57927, 6709), (59002, 7858),
    (62829, 10936), (72529, 6707), (75735, 2), (76597, 8923), (76666, 11349), (79054, 9395), (83942, 10106), (84681, 6549),
    (87277, 8370), (88498, 8055), (97533, 7379), (103892, 6933), (104640, 8667), (105198, 1), (108287, 10101), (112578, 1),
    (115080, 6550), (118877, 4), (122877, 9110), (123037, 10577)],
  [
    (4396, 6898), (7061, 6904), (7774, 7420), (12513, 10841), (14677, 10551), (17507, 15005), (30936, 6937), (33668, 10770),
    (44532, 7478), (45313, 7673), (47233, 11348), (50856, 6941), (51547, 9105), (55467, 3), (63067, 8157), (64726, 10103),
    (67851, 9817), (70345, 10556), (75363, 8765), (79951, 9239), (87283, 7100), (87977, 8343), (87999, 15735), (88361, 11642),
    (88893, 1), (89623, 1), (92576, 8378), (93470, 11737), (101471, 7033), (115486, 7857), (116219, 1), (118891, 8345),
    (120143, 10588), (127099, 5), (130672, 6552)],
  [
    (4429, 6906), (9857, 7473), (16435, 6937), (17571, 10455), (21312, 7863), (23745, 8050), (27269, 7027), (33614, 7314),
    (36859, 7416), (38214, 8049), (59207, 12989), (59385, 6743), (64760, 8153), (65885, 6546), (65975, 9242), (67527, 3),
    (70021, 7419), (72603, 1), (73831, 11219), (76867, 7418), (77015, 9393), (79010, 7986), (85597, 6909), (87125, 1),
    (87782, 7037), (89015, 7093), (92308, 2), (93257, 3), (95167, 1), (97491, 7864), (101891, 7793), (102135, 1),
    (107082, 15165), (107562, 7185), (111929, 10548), (112163, 10363), (114608, 8058), (117529, 7029), (118735, 12978), (121310, 8347),
    (127709, 8148), (128325, 7675)],
  [
    (11873, 1), (12480, 7033), (13274, 10295), (13640, 2), (21923, 8056), (28879, 8339), (34389, 9878), (36085, 9238),
    (40209, 10262), (43254, 9109), (44002, 6747), (47199, 14586), (47223, 4), (53052, 6934), (57435, 1), (59541, 6900),
    (59910, 9905), (60801, 6545), (63157, 9491), (63897, 7804), (64681, 7098), (65162, 6716), (68891, 1), (70900, 14522),
    (73272, 8151), (78498, 9721), (85588, 6555), (86992, 6935), (91362, 12315), (91424, 9147), (96985, 8348), (98182, 7387),
    (100271, 10845), (100792, 6905), (104126, 7674), (111648, 11061), (115182, 11513), (120291, 10291), (120432, 11897), (124451, 6547)],
  [
    (11522, 12023), (12521, 7029), (19002, 8370), (23861, 1), (27748, 13650), (30648, 11741), (31487, 15249), (31700, 9913),
    (33655, 8763), (34661, 8380), (35084, 7027), (35332, 12026), (39119, 10840), (39816, 15729), (40419, 9586), (49251, 9715),
    (51253, 7419), (57483, 8660), (64488, 6716), (64883, 6712), (67225, 13813), (72370, 6934), (87210, 10098), (88738, 12759),
    (92486, 1), (102032, 8373), (104177, 7666), (107600, 9013), (109365, 2), (119518, 2), (119864, 3), (126026, 8156),
    (126462, 9498)],
  [
    (2946, 8921), (4234, 9713), (20299, 10580), (27626, 6556), (41219, 10106), (42133, 8374), (59360, 9885), (59895, 2),
    (74773, 12950), (75124, 11890), (76693, 8061), (79054, 12753), (81211, 1), (81533, 7378), (87140, 9016), (102699, 13746),
    (104558, 9818), (107168, 6747), (120973, 6907), (130019, 6929)],
  [
    (3894, 13658), (3906, 8760), (12548, 11058), (18197, 11224), (19043, 8757), (19595, 8923), (22908, 7313), (23225, 8376),
    (23628, 13751), (24559, 6739), (30267, 7195), (30672, 14524), (34620, 6904), (39590, 7990), (45611, 12948), (46087, 10458),
    (50684, 9880), (55995, 7988), (56239, 7410), (58675, 1), (61299, 7188), (63625, 1), (66545, 7186), (67191, 7187),
    (74694, 6548), (77943, 7385), (78430, 7485), (80247, 8343), (81144, 7483), (86608, 12019), (89010, 7475), (94710, 6552),
    (97547, 1), (98904, 10098), (101406, 7192), (101997, 2), (105105, 1), (106020, 11901), (112952, 6553), (121738, 7385),
    (128611, 9393), (128783, 1)],
  [
    (4557, 12376), (14282, 9722), (16858, 7987), (26578, 11635), (28657, 9877), (36891, 12020), (43105, 8346), (47135, 15066),
    (48728, 7864), (50787, 12188), (57349, 1), (57985, 8377), (58480, 6705), (61987, 7323), (63603, 7032), (64226, 1),
    (66967, 2), (69140, 7090), (69616, 10109), (72104, 7671), (77119, 6553), (77757, 7420), (80549, 10258), (82748, 2),
    (84021, 13809), (84366, 11224), (85239, 2), (91497, 8343), (98899, 3), (100110, 6546), (105870, 6905), (113203, 7409),
    (117699, 11900), (121642, 15256), (121809, 1), (130157, 6748)]]

set_option maxRecDepth 4096 in
private def certificatePart_8 : List (List (ℕ × ℕ)) := [
  [
    (3733, 10364), (5198, 10268), (7939, 7869), (17195, 6712), (21929, 15485), (25561, 14993), (30950, 7805), (32963, 8753),
    (33962, 7869), (36491, 6932), (42111, 10557), (45760, 7320), (46113, 1), (50064, 6707), (51857, 7384), (53611, 6897),
    (61630, 2), (63174, 6549), (65458, 14712), (67850, 1), (71344, 6551), (78397, 9811), (79916, 2), (81733, 7801),
    (87881, 1), (89621, 6931), (96331, 7666), (104903, 7793), (109369, 1), (109741, 9882), (112552, 12956), (113278, 2),
    (117613, 1), (130510, 15958)],
  [
    (714, 7099), (12358, 7863), (21121, 6555), (25543, 6556), (26577, 5), (26771, 8381), (27655, 2), (31568, 13169),
    (33714, 6552), (41189, 6934), (45786, 7190), (47175, 7421), (48339, 8923), (51702, 6709), (56214, 8758), (58956, 8344),
    (64722, 6546), (68908, 6550), (71937, 10778), (74372, 9499), (81252, 6547), (93389, 7191), (97130, 4), (97763, 9149),
    (103628, 14107), (107918, 7314), (108285, 7477), (108889, 12373), (116767, 7381), (122268, 9021), (123818, 6899), (125964, 8059),
    (127443, 9011), (129972, 1)],
  [
    (887, 2), (3561, 7799), (6838, 2), (8618, 15157), (20917, 2), (36284, 7411), (38630, 13137), (47488, 15640),
    (62943, 9885), (67018, 2), (72506, 7994), (72837, 7027), (79245, 15537), (83621, 3), (83992, 10930), (86187, 6708),
    (89901, 7986), (94832, 6907), (98717, 1), (100950, 7482), (101167, 9014), (107630, 11353), (108387, 1), (113028, 6932),
    (126289, 9149)],
  [
    (6631, 6748), (7494, 9815), (9060, 6931), (9705, 10102), (12113, 10777), (22333, 2), (23799, 10773), (26944, 9489),
    (31055, 10263), (32976, 9235), (33499, 1), (34655, 7484), (38358, 12180), (46511, 1), (49051, 9619), (53911, 1),
    (60136, 9911), (70929, 9914), (71711, 14708), (75319, 9009), (78904, 7797), (79797, 6549), (81879, 6546), (86881, 1),
    (87599, 12024), (98185, 2), (114367, 10268), (128429, 10108)],
  [
    (557, 3), (1650, 1), (5689, 1), (5785, 1), (10715, 2), (13905, 3), (17972, 1), (19798, 10837),
    (21845, 15541), (22785, 7993), (25617, 1), (31154, 10449), (35255, 6930), (39200, 7377), (45767, 7800), (61384, 7793),
    (62678, 7416), (62947, 6742), (64661, 7187), (73758, 11514), (74287, 1), (77944, 11065), (84314, 6546), (85816, 9713),
    (90839, 6), (91440, 15482), (92672, 2), (93599, 11226), (94343, 13245), (96435, 7672), (104113, 7322), (113566, 10099),
    (113899, 11826), (118642, 8661)],
  [
    (1010, 7485), (3732, 7387), (9973, 5), (24202, 10294), (29125, 9018), (41449, 2), (44692, 8343), (52071, 10101),
    (52986, 6940), (53206, 6548), (60514, 8664), (69957, 7317), (85367, 13236), (87403, 9501), (96350, 7192), (96929, 7389),
    (103760, 6908), (104011, 12313), (104287, 1), (105867, 6705), (107266, 3), (107776, 6941), (107894, 6708), (109839, 12371),
    (113069, 11637), (118865, 9725), (119722, 9016), (120541, 11827), (125408, 7804)],
  [
    (2127, 9619), (6378, 14205), (6700, 6898), (10485, 9233), (16628, 15640), (19179, 6929), (21954, 7028), (42595, 8339),
    (47228, 9143), (51707, 6902), (60009, 10554), (63746, 6908), (63914, 8914), (64825, 7315), (65358, 6553), (65480, 9626),
    (68943, 7032), (72162, 11640), (78180, 1), (82596, 14514), (85015, 7322), (86790, 9812), (93230, 7194), (94161, 9911),
    (97320, 12377), (97818, 10937), (104105, 7027), (104572, 3), (110432, 6903), (112168, 8374), (114148, 9593), (121340, 1),
    (125158, 9107), (125755, 11737)],
  [
    (1206, 12185), (4598, 14042), (9352, 14107), (14540, 11506), (19242, 9908), (21909, 3), (27167, 7477), (38926, 6715),
    (41364, 9242), (46004, 7668), (52195, 13276), (56386, 9587), (56883, 9400), (57001, 9908), (57169, 6548), (58778, 2),
    (59447, 11346), (63588, 11897), (71612, 12370), (71657, 13818), (76350, 7985), (79730, 13725), (81499, 2), (87803, 10107),
    (89477, 7318), (89865, 1), (123823, 7415), (124698, 4), (125035, 7380), (130510, 9818)],
  [
    (1548, 9721), (12998, 7419), (13947, 13243), (14004, 7413), (18270, 6545), (26752, 8058), (30248, 15735), (31894, 11069),
    (34013, 2), (38165, 9140), (40644, 10586), (46398, 9400), (56857, 10845), (58818, 10300), (63000, 14521), (63615, 2),
    (63936, 9490), (64543, 12308), (68169, 6939), (68546, 6904), (69733, 1), (70570, 14584), (70603, 7384), (70818, 1),
    (72709, 10356), (73904, 11832), (75558, 9617), (78561, 6939), (87477, 7864), (89946, 7095), (94320, 9879), (97103, 1),
    (98629, 7193), (99688, 1), (101036, 12313), (104904, 8151), (105469, 8914), (110023, 7096), (112678, 8051), (113091, 9245),
    (120931, 9912), (130758, 2)],
  [
    (3113, 14869), (6332, 7802), (9210, 7798), (9657, 2), (12907, 1), (21690, 1), (26551, 15955), (26871, 9239),
    (36525, 7382), (44951, 9595), (44992, 6901), (52358, 7), (61270, 10098), (69723, 7388), (70788, 8060), (72638, 7669),
    (78069, 6909), (80678, 7859), (83097, 1), (92743, 9906), (100816, 15484), (114695, 9626), (124760, 2), (124992, 6556),
    (125896, 4), (126665, 9497), (128419, 7189), (130650, 11354)],
  [
    (18, 7191), (907, 7190), (6017, 8343), (6630, 7319), (7381, 7186), (14161, 9811), (21560, 15537), (29368, 6712),
    (29755, 7995), (30633, 8372), (34169, 8150), (40444, 8380), (42094, 2), (45109, 7025), (49408, 7191), (60822, 1),
    (62771, 9143), (67293, 8061), (71419, 12125), (72791, 7867), (74438, 10291), (76336, 9010), (77339, 9489), (84460, 1),
    (91457, 9589), (96085, 10268), (101521, 6741), (102002, 1), (107370, 1), (119522, 7321)],
  [
    (1327, 10552), (7427, 1), (12183, 8665), (13818, 9629), (15822, 6705), (16678, 6749), (26614, 15481), (28714, 13651),
    (35630, 7858), (36396, 1), (41154, 9235), (46562, 1), (46919, 1), (47293, 7100), (51092, 3), (56079, 7485),
    (60278, 7378), (62517, 7798), (62540, 15959), (67881, 4), (76187, 11506), (86574, 7868), (88617, 1), (96561, 12028),
    (100413, 1), (101268, 7481), (107490, 12024), (111166, 6551), (122215, 7867), (122802, 1), (126288, 1), (129209, 6546)]]

set_option maxRecDepth 4096 in
private def certificatePart_9 : List (List (ℕ × ℕ)) := [
  [
    (3015, 6908), (5080, 6940), (6213, 15164), (6460, 13745), (11326, 14034), (12447, 3), (12619, 7027), (19185, 11637),
    (20659, 7384), (22000, 6712), (33760, 9113), (35601, 6738), (38662, 9405), (42293, 7189), (44911, 13723), (46694, 7857),
    (47177, 10098), (50320, 7482), (63124, 6743), (72117, 14709), (76379, 10454), (78318, 1), (81409, 8146), (87152, 5),
    (89232, 12370), (109416, 5), (111731, 7098), (117664, 6744), (123203, 9879), (127996, 7389)],
  [
    (2999, 2), (7205, 1), (12511, 13181), (14292, 15960), (14588, 7099), (17431, 10578), (21560, 12593), (24689, 7383),
    (30056, 13715), (30129, 3), (30944, 11064), (33484, 9021), (37149, 9148), (37739, 7037), (45055, 9399), (51212, 5),
    (52955, 8338), (70505, 5), (72436, 7385), (73875, 6745), (79984, 15156), (87180, 1), (91579, 9809), (93606, 9109),
    (109678, 9910), (116488, 15066), (123744, 9626), (127917, 9875), (128464, 15255), (129366, 7378)],
  [
    (3591, 7089), (6806, 9592), (6911, 10300), (11409, 7994), (12070, 2), (12711, 7188), (13137, 7384), (18816, 6907),
    (24583, 10362), (26120, 15481), (31291, 1), (31705, 8379), (33848, 1), (49868, 7189), (52649, 14873), (55200, 10365),
    (56353, 6908), (62966, 9492), (68620, 7096), (69782, 7378), (73527, 1), (79489, 9813), (88111, 7867), (105434, 8663),
    (106482, 3), (108525, 7797), (110702, 7995), (111964, 8669), (120994, 9496), (121812, 13717), (125576, 2), (126109, 7986),
    (130500, 6743)],
  [
    (8873, 13816), (9075, 10588), (14875, 6710), (19774, 14520), (22042, 2), (32571, 1), (36246, 11732), (36567, 1),
    (37095, 7187), (43597, 7989), (45805, 13270), (48223, 6553), (48259, 9881), (49570, 1), (50398, 9013), (57750, 1),
    (58002, 7481), (61100, 7101), (64764, 10555), (65724, 8370), (72568, 10301), (76976, 7033), (79631, 9401), (81323, 10299),
    (83096, 11351), (86143, 2), (90916, 9594), (99947, 8665), (100987, 7419), (103012, 10841), (103945, 7987), (105376, 7484),
    (112087, 7415), (115074, 13430), (115340, 7026), (125552, 8371), (128175, 11505)],
  [
    (2621, 2), (7551, 1), (8715, 11739), (14713, 11509), (18836, 1), (28561, 7482), (39162, 9145), (40349, 8915),
    (47939, 1), (51276, 10450), (53385, 9242), (54958, 1), (56606, 5), (63391, 15538), (64656, 11825), (64790, 7100),
    (70137, 8370), (72708, 11357), (75267, 7865), (77676, 1), (79152, 6897), (81269, 10587), (83230, 7197), (84642, 7036),
    (98402, 7667), (103993, 11345), (115011, 6705), (115286, 6936), (117609, 1), (121541, 8347), (126889, 1), (130418, 13755)],
  [
    (5896, 11734), (8603, 7801), (8686, 3), (11406, 7379), (11888, 8150), (13380, 7025), (15983, 1), (19275, 7318),
    (39774, 7381), (40708, 9009), (45220, 6552), (56572, 2), (57471, 6707), (59303, 14995), (65820, 14993), (65920, 7385),
    (68504, 7801), (78232, 8761), (78565, 11896), (94068, 13138), (101841, 3), (105896, 12764), (108934, 11058), (112181, 11734),
    (115372, 7866), (123081, 6898), (124359, 10773)],
  [
    (19273, 7415), (29653, 9400), (35174, 5), (36891, 13815), (45933, 2), (47256, 7025), (47750, 7862), (47908, 6737),
    (48746, 6897), (66375, 1), (75127, 12983), (83085, 9624), (84347, 6711), (84505, 7196), (90686, 6936), (100749, 1),
    (119814, 7989), (119843, 10266), (120395, 4), (123156, 1), (127021, 1)],
  [
    (3079, 9721), (13452, 9621), (19788, 6545), (20012, 7986), (23226, 5), (26914, 9115), (33771, 9590), (35524, 9014),
    (45138, 13273), (45298, 9907), (52241, 9876), (61430, 6748), (66845, 9106), (66878, 8150), (67063, 1), (71082, 1),
    (74156, 7377), (74442, 7985), (76652, 3), (110258, 6554), (111626, 9395), (117354, 9723), (120271, 12376), (121000, 7187),
    (125725, 9917), (127164, 9397), (129110, 9144)],
  [
    (5313, 12122), (7499, 15641), (7990, 7987), (8497, 10454), (12995, 8057), (24714, 1), (27466, 6934), (30829, 9626),
    (35337, 9714), (38345, 9875), (38660, 7801), (40224, 8660), (40443, 12117), (42527, 3), (49040, 1), (54841, 11350),
    (61168, 7473), (70116, 8921), (73124, 2), (79999, 1), (80190, 7484), (85422, 7869), (88973, 8659), (89408, 9625),
    (96337, 9716), (97486, 6547), (98138, 6739), (105766, 7377), (106547, 8338), (117399, 6744), (129035, 1), (129317, 8765)],
  [
    (6635, 13142), (7557, 13718), (16706, 10780), (17430, 10586), (25002, 9009), (25348, 10842), (27177, 10449), (28164, 9715),
    (29842, 2), (33512, 7865), (50280, 8667), (52016, 8760), (52929, 8049), (57674, 14519), (61329, 7480), (72094, 10450),
    (77186, 14577), (77593, 8925), (88387, 9720), (91232, 14866), (93003, 13652), (94716, 10930), (99968, 1), (105607, 8369),
    (109114, 8146), (114502, 1), (114713, 8146), (120004, 7666), (124281, 10269), (130167, 9)],
  [
    (1688, 2), (8429, 9882), (17976, 15965), (19795, 9714), (20157, 7094), (25805, 8150), (31262, 6547), (32132, 8378),
    (38653, 8374), (40357, 10297), (46303, 9627), (48338, 8149), (53499, 1), (54450, 6710), (60599, 1), (62122, 9816),
    (65122, 9818), (66732, 10457), (77790, 7100), (78093, 14132), (80637, 12598), (85048, 7096), (88186, 11829), (90194, 7100),
    (90447, 6930), (97732, 10258), (101009, 7800), (101374, 7325), (110942, 14995), (112002, 12310), (115728, 2), (118547, 3),
    (119180, 9623), (119877, 7795), (121531, 2), (124098, 6737), (125451, 1), (130478, 12599)],
  [
    (110, 3), (9757, 1), (10425, 1), (11642, 8347), (14007, 9916), (16657, 7097), (18786, 9106), (21972, 11735),
    (22539, 6553), (27558, 4), (32951, 9497), (35826, 6711), (38662, 6556), (47660, 6556), (67403, 8145), (67823, 11354),
    (71824, 10361), (78213, 6549), (80614, 8761), (81185, 15734), (87154, 11512), (90852, 1), (91939, 15063), (92413, 10932),
    (94821, 7479), (99750, 11223), (100032, 12118), (105480, 7676), (105693, 12025), (107092, 8913), (112636, 7994), (112679, 6908),
    (115209, 12312), (115971, 9497), (122364, 6899), (124131, 13266), (124213, 9009), (126945, 8155), (127795, 7195)]]

set_option maxRecDepth 4096 in
private def certificatePart_10 : List (List (ℕ × ℕ)) := [
  [
    (3250, 6711), (4656, 9148), (5929, 9398), (7733, 14139), (8743, 6740), (12193, 7317), (12336, 2), (16266, 6551),
    (26967, 14195), (33191, 12758), (36880, 8058), (39355, 14105), (52474, 12113), (60362, 11635), (64012, 2), (65269, 10291),
    (76368, 11068), (81476, 7382), (87257, 7666), (92670, 1), (92807, 7859), (94699, 10363), (96809, 10776), (98886, 6707),
    (99220, 8152), (112012, 11738), (122598, 8662), (124607, 2), (130001, 7321), (130323, 7322)],
  [
    (6749, 3), (6940, 9713), (14028, 7377), (16587, 7868), (18385, 9114), (23142, 7804), (24259, 7094), (32048, 6742),
    (34049, 6905), (39144, 2), (41847, 7860), (47366, 7095), (47374, 10452), (49359, 7029), (53973, 9876), (55117, 10266),
    (56218, 7861), (68659, 14865), (75626, 13809), (82847, 9012), (84158, 8925), (86290, 7195), (88732, 7090), (89686, 6713),
    (92901, 9724), (106452, 6904), (116194, 7985), (117401, 2), (120338, 7414), (126947, 10451)],
  [
    (1515, 1), (1914, 7383), (2765, 10267), (8710, 9244), (9069, 9494), (10987, 6903), (19832, 10264), (23530, 8663),
    (24272, 7192), (31588, 11511), (35894, 7858), (38591, 7985), (42075, 14196), (55430, 1), (55446, 6712), (55565, 2),
    (55870, 14036), (59276, 6738), (68244, 1), (70698, 6906), (75234, 6715), (75817, 13819), (76909, 8918), (78161, 7863),
    (95671, 12314), (95936, 4), (97497, 7479), (98988, 6552), (99384, 2), (101289, 6905), (113628, 7316), (116317, 7192),
    (118423, 7863), (119212, 2), (124873, 3), (125305, 7676), (129472, 8667), (129541, 10098)],
  [
    (2046, 6706), (16513, 2), (20153, 7089), (21141, 1), (26324, 7386), (30770, 2), (36425, 7093), (41627, 15060),
    (41650, 7416), (43296, 10453), (55250, 1), (56305, 8346), (58261, 10548), (60607, 8761), (63584, 13430), (63942, 7377),
    (69551, 6907), (76215, 1), (77422, 4), (80190, 15963), (83230, 1), (85768, 7321), (85989, 9585), (91610, 6550),
    (93385, 1), (103501, 6716), (106378, 10266), (106862, 7093), (106880, 2), (108446, 13722), (110447, 8918), (112797, 11898),
    (118190, 9143), (121508, 7096), (121755, 1), (121915, 14035), (123233, 3), (124097, 4), (127482, 15737), (129523, 12183),
    (130758, 3)],
  [
    (14113, 8059), (14431, 6908), (15413, 7795), (23861, 12957), (29135, 8380), (29305, 9492), (33042, 6936), (42307, 7096),
    (46818, 1), (47643, 1), (50587, 6712), (52913, 12985), (64322, 8661), (67170, 9879), (69874, 6932), (71359, 2),
    (77679, 6705), (80487, 11226), (83607, 12124), (83630, 7670), (90329, 7381), (91926, 7379), (92508, 11351), (107870, 10359),
    (108835, 6555), (111038, 7092), (116172, 1), (121466, 9879), (127438, 7483), (130409, 2)],
  [
    (6029, 10296), (6548, 7094), (8079, 7865), (10895, 8059), (14992, 7191), (17923, 9401), (18419, 12952), (28355, 1),
    (36760, 7801), (37670, 6748), (45734, 9115), (48503, 9144), (50509, 7091), (53026, 9245), (66384, 7419), (68557, 8148),
    (68868, 6897), (73458, 7993), (84393, 6932), (85203, 14872), (89546, 6747), (89822, 6938), (90676, 10546), (92424, 7380),
    (94179, 6705), (107526, 5), (108736, 7669), (111119, 1), (112987, 7676), (114247, 7416), (116465, 9113), (118108, 1)],
  [
    (3066, 7476), (4914, 11350), (12795, 9009), (13292, 1), (15942, 1), (17105, 8755), (21183, 12372), (21888, 8347),
    (25819, 14109), (26788, 6902), (32083, 7033), (32940, 10364), (39043, 3), (39918, 1), (43220, 10584), (49523, 7477),
    (55208, 6746), (63285, 13140), (63954, 6551), (67344, 7474), (77770, 9594), (77819, 6744), (82332, 8056), (83563, 7316),
    (89335, 9591), (102187, 8348), (112447, 15069), (113704, 6897), (121325, 1)],
  [
    (26, 10259), (776, 8), (4038, 2), (14173, 15543), (14480, 7992), (15646, 6554), (18750, 6935), (21554, 7196),
    (30210, 9622), (33156, 8663), (35026, 13713), (37400, 10586), (37423, 6550), (43125, 7672), (49645, 8375), (53064, 10549),
    (61180, 2), (62028, 7795), (62169, 7665), (65566, 8668), (70232, 9011), (72052, 1), (78165, 10553), (79485, 6737),
    (79998, 11734), (84036, 8341), (86555, 8059), (90153, 12028), (92808, 6713), (94029, 1), (104763, 8150), (106823, 1),
    (114763, 7858), (130821, 8660)],
  [
    (1162, 7866), (1962, 1), (2290, 6714), (3686, 1), (5177, 1), (8226, 7101), (15233, 9112), (23634, 6749),
    (25027, 1), (28278, 1), (29547, 7665), (36688, 12375), (40574, 2), (42633, 1), (47116, 5), (47783, 8377),
    (57476, 2), (60873, 2), (68552, 1), (71775, 7987), (74052, 10259), (79431, 1), (80612, 7385), (80927, 4),
    (87595, 8913), (88651, 6545), (93395, 8915), (94038, 6739), (100792, 6746), (109604, 1), (112243, 8379), (114484, 10261),
    (123438, 9880), (128687, 7381)],
  [
    (4157, 7191), (6795, 12371), (16709, 11226), (22804, 1), (34921, 10267), (39193, 7322), (45451, 6907), (54442, 2),
    (56583, 9629), (66573, 1), (76378, 14103), (80000, 6712), (94614, 9490), (103115, 8149), (103837, 7473), (121834, 2),
    (127255, 10933)],
  [
    (12504, 9393), (13768, 13752), (13939, 6), (14737, 9492), (21263, 13755), (22853, 2), (24089, 1), (27668, 10588),
    (29518, 1), (29747, 7193), (30582, 7190), (30925, 6909), (30939, 10777), (32508, 1), (35178, 7416), (39412, 1),
    (40750, 10108), (41691, 10584), (46419, 10460), (57068, 6748), (57624, 12026), (61375, 8370), (62113, 9909), (70922, 8346),
    (73260, 7026), (75432, 12597), (78070, 6551), (81402, 7320), (84501, 1), (87133, 8762), (91832, 11729), (97667, 1),
    (99417, 10545), (99691, 8345), (110554, 7031), (112975, 1), (119984, 2)],
  [
    (134, 1), (2814, 7035), (6626, 9143), (13164, 2), (15313, 6551), (27516, 8338), (31046, 15960), (39430, 9495),
    (39576, 6556), (39844, 11227), (40557, 1), (49576, 8057), (61129, 9498), (62830, 7095), (63960, 13140), (65699, 8145),
    (71979, 1), (74583, 7861), (82170, 7030), (85139, 15156), (93720, 6714), (93897, 11740), (96432, 1), (101549, 6708),
    (102477, 6546), (106851, 2), (111351, 7089), (117526, 8339), (118899, 10546), (120212, 9109), (121180, 7476), (127877, 4)]]

set_option maxRecDepth 4096 in
private def certificatePart_11 : List (List (ℕ × ℕ)) := [
  [
    (57, 9812), (7914, 9148), (11483, 8916), (12938, 6708), (18156, 13276), (19760, 8145), (22914, 14710), (28023, 14196),
    (28572, 6748), (29842, 1), (32581, 15484), (38195, 12186), (40019, 1), (40870, 14109), (50546, 7034), (51494, 11069),
    (54674, 6748), (57520, 6900), (77415, 8913), (96960, 7095), (99497, 7668), (100866, 12953), (103157, 10105), (103997, 12950),
    (105008, 6749), (114332, 11229), (122323, 9912), (123086, 6546), (126354, 6554)],
  [
    (2143, 10459), (2439, 6899), (5079, 7027), (10595, 6746), (12619, 9116), (17577, 6939), (21579, 12305), (33477, 3),
    (35002, 9629), (39584, 7025), (43358, 1), (60939, 9106), (66128, 7796), (77283, 7317), (79190, 1), (86389, 10362),
    (86730, 7096), (88133, 8913), (100398, 9112), (104371, 9233), (105152, 10362), (105309, 7093), (106371, 9500), (112923, 9909),
    (113256, 2), (113862, 9497), (119259, 8666), (122709, 6740), (125283, 6708), (126758, 10257), (128851, 11220), (128917, 8349),
    (129493, 9501)],
  [
    (7022, 7413), (11511, 6548), (12926, 6898), (16702, 8342), (22131, 6908), (23536, 15250), (27911, 7387), (32301, 7481),
    (36971, 7481), (44265, 6939), (51208, 6742), (56995, 10262), (59260, 4), (60301, 11645), (64089, 7420), (65248, 9820),
    (66580, 2), (75221, 11225), (75790, 7029), (78258, 13749), (78913, 7675), (82703, 3), (89477, 10840), (96788, 8151),
    (99856, 7096), (111344, 9494), (111666, 8921), (114219, 6707)],
  [
    (5241, 7099), (6326, 11350), (9656, 8157), (13622, 7188), (16910, 8347), (18009, 15061), (21490, 7379), (21621, 2),
    (23026, 10778), (24491, 7485), (29502, 11639), (30328, 6709), (42735, 11060), (43634, 15058), (44275, 9110), (44364, 8050),
    (45370, 6708), (57232, 8661), (61962, 12985), (62612, 2), (64719, 9493), (70314, 9718), (79709, 13274), (81049, 12313),
    (84364, 7484), (87299, 9500), (88615, 14045), (91660, 9013), (103823, 7388), (106424, 6555), (106982, 11356), (112310, 6553),
    (120382, 7478), (126411, 10456), (130487, 9019)],
  [
    (6976, 11636), (11053, 6747), (20730, 13430), (26748, 10268), (30770, 7189), (32269, 6738), (36186, 1), (40775, 9234),
    (42132, 10268), (48837, 12380), (53999, 9585), (54391, 9115), (68088, 7318), (68224, 6898), (71599, 11740), (83751, 7797),
    (86499, 10266), (88603, 8055), (89121, 6900), (101790, 10930), (105335, 10772), (113948, 9591), (117019, 8054), (118220, 6898),
    (119301, 6716), (120505, 14141), (122874, 6741), (123538, 8149)],
  [
    (1362, 7793), (6213, 7387), (9153, 7858), (18418, 2), (21845, 13654), (22857, 1), (30004, 7857), (35446, 2),
    (37964, 7989), (41246, 7381), (41311, 3), (44834, 6707), (64072, 6908), (68569, 9910), (71880, 8917), (72455, 14583),
    (73269, 7379), (75871, 2), (78770, 8764), (80068, 10935), (85495, 9814), (86133, 6557), (87127, 8755), (98776, 9146),
    (98950, 2), (102712, 9018), (107560, 12760), (109852, 12977), (111112, 6738), (113165, 7387), (117352, 7986), (119870, 9718),
    (122792, 9907), (128048, 7099), (130344, 9908)],
  [
    (4237, 6932), (7009, 12025), (11981, 6705), (35319, 10779), (36752, 7097), (41507, 8923), (43086, 6550), (47302, 10549),
    (49333, 1), (49948, 2), (56786, 11738), (58040, 15537), (66746, 6741), (67752, 9015), (69720, 14043), (70126, 6899),
    (81971, 3), (82845, 1), (89852, 11892), (89993, 8661), (92166, 6550), (95529, 6716), (95885, 9116), (105391, 7192),
    (107716, 8764), (112145, 8664), (126967, 12759), (127937, 7417), (129371, 7320), (129925, 13432)],
  [
    (794, 11220), (1989, 7667), (3622, 9625), (4985, 10775), (6715, 7410), (10221, 6707), (12869, 9814), (14766, 7418),
    (17555, 1), (20064, 9718), (30957, 7858), (31992, 15254), (32549, 7992), (38077, 12024), (40798, 15637), (44123, 8760),
    (56082, 9117), (57402, 7412), (64680, 12114), (64891, 8665), (71345, 7188), (74483, 1), (75393, 8344), (81518, 12183),
    (88606, 15004), (89781, 1), (91985, 6903), (98555, 15638), (98771, 7411), (101470, 7677), (105727, 3), (119908, 2),
    (120129, 7794), (120500, 7032), (123743, 7989)],
  [
    (11380, 6710), (14458, 14034), (15126, 7323), (23124, 10290), (23934, 9912), (24488, 7421), (27651, 8156), (37942, 11512),
    (46207, 9107), (50422, 6553), (54217, 9110), (56529, 7799), (60160, 7093), (65302, 3), (65794, 8337), (66217, 7314),
    (73901, 14129), (76789, 2), (83407, 7315), (93547, 11635), (96905, 9500), (98524, 6555), (104238, 7666), (107448, 10552),
    (110854, 6747), (111061, 9142), (118858, 9398), (120667, 11227), (126970, 9714), (129743, 7857), (130698, 10838)],
  [
    (1244, 9491), (8467, 9143), (16551, 13143), (26845, 8146), (31464, 7097), (31690, 6941), (39924, 9399), (40342, 9717),
    (41851, 13148), (42262, 9405), (54134, 12600), (54593, 9908), (57887, 7324), (59470, 6714), (61286, 9588), (64470, 9113),
    (75865, 12028), (76332, 7098), (77874, 10557), (86376, 6546), (87989, 8759), (90713, 6934), (93978, 1), (102168, 11512),
    (105111, 10363), (106352, 7412), (110331, 6711)],
  [
    (412, 7025), (1502, 10551), (4039, 14197), (6225, 9149), (13598, 6904), (17773, 9909), (18272, 7421), (20372, 7026),
    (20669, 6937), (21947, 1), (22761, 8151), (24716, 9138), (30812, 6550), (43201, 8054), (50427, 6709), (63301, 9724),
    (64407, 1), (73246, 6716), (75017, 9402), (76057, 11066), (79955, 9879), (82293, 1), (83988, 7480), (92043, 11068),
    (96270, 13271), (97297, 1), (97495, 10456), (99446, 10580), (106689, 9239), (117797, 14522), (121680, 6739), (124749, 6549),
    (128120, 3)],
  [
    (15286, 10770), (18238, 6905), (23112, 1), (25641, 1), (35226, 2), (39996, 6903), (45523, 11064), (49054, 8765),
    (54225, 7482), (55243, 7803), (55505, 6706), (56211, 8155), (58166, 8049), (62257, 7866), (65517, 9812), (68779, 11506),
    (76443, 1), (78038, 9717), (78219, 7097), (78266, 6553), (83316, 8049), (84541, 11831), (92211, 1), (97334, 7322),
    (98462, 2), (105270, 10356), (106756, 9235), (107817, 8338), (111467, 10455), (119391, 7475), (123574, 10555)]]

set_option maxRecDepth 4096 in
private def certificatePart_12 : List (List (ℕ × ℕ)) := [
  [
    (5807, 6900), (5929, 10293), (7546, 1), (9471, 7676), (10223, 9721), (14488, 7316), (16102, 7380), (17649, 8147),
    (22018, 8757), (26379, 6), (33935, 9875), (35741, 7185), (37636, 9021), (37817, 7377), (39770, 8057), (40922, 7091),
    (41454, 1), (42491, 4), (43473, 10262), (50212, 7475), (51277, 7194), (56267, 7030), (59351, 7989), (62877, 8341),
    (68052, 8377), (72024, 2), (72859, 8763), (74292, 9394), (75295, 6741), (76277, 8148), (84455, 8339), (85364, 1),
    (91965, 10099), (93498, 10101), (105371, 6706), (106437, 8658), (115101, 1), (115514, 9010), (115593, 6545), (121815, 15473),
    (126323, 8378), (127346, 10260), (128304, 1), (130006, 8151)],
  [
    (17665, 9591), (24287, 7100), (33936, 1), (33995, 6707), (38753, 1), (51490, 1), (53288, 11224), (59875, 15479),
    (60902, 11517), (61132, 14193), (72976, 8370), (81625, 7322), (85330, 8668), (99470, 14705), (100671, 6745), (105185, 7194),
    (107232, 6747), (114771, 6546), (122214, 7862), (122877, 7319)],
  [
    (3142, 9809), (14696, 11221), (15240, 13139), (21441, 7675), (27605, 5), (28619, 6742), (42035, 7382), (48793, 6556),
    (49584, 7412), (49725, 9594), (55458, 8378), (57427, 13821), (65055, 9809), (65446, 10108), (66766, 2), (68072, 10834),
    (68971, 10836), (72971, 15857), (77046, 9233), (78267, 7320), (80367, 1), (81851, 3), (85157, 9143), (85386, 1),
    (86168, 13813), (88979, 10841), (90986, 2), (92503, 6711), (104729, 6748), (106438, 9721), (114442, 1), (117228, 7799),
    (119293, 10290), (126611, 7099), (128682, 13265)],
  [
    (157, 8664), (6227, 9877), (8585, 11351), (9126, 7382), (11786, 9243), (16024, 13243), (23162, 7673), (25016, 11901),
    (26382, 7386), (28579, 1), (39147, 7389), (48524, 6713), (53883, 11355), (54590, 7801), (60738, 6), (62046, 6932),
    (63395, 7037), (67368, 8154), (68052, 7668), (69933, 1), (75865, 7421), (82198, 11640), (96325, 9400), (98363, 6744),
    (99274, 9393), (110482, 11511), (110591, 1), (110654, 11741), (115956, 7412), (116651, 6556), (120728, 7417), (122787, 15259)],
  [
    (1841, 7091), (12109, 8664), (13989, 1), (17884, 7857), (20251, 7671), (20421, 6935), (36212, 9811), (38581, 11633),
    (39831, 10299), (42752, 7324), (43318, 11892), (45596, 10266), (46145, 6738), (47824, 5), (49401, 7386), (70414, 7388),
    (70936, 8156), (79167, 7382), (82742, 9917), (86469, 14037), (102345, 6898), (114182, 9717), (122783, 13651), (123660, 7415),
    (125385, 15863), (127958, 8343), (129984, 13716)],
  [
    (10649, 8663), (11652, 7098), (14436, 6939), (15552, 1), (18818, 7857), (23110, 7670), (27108, 6936), (27201, 9147),
    (31202, 15005), (35109, 7101), (36457, 2), (39744, 9149), (41237, 6705), (44186, 7670), (46783, 15738), (49101, 3),
    (49234, 6556), (60734, 6933), (61038, 7989), (67110, 7387), (73511, 14196), (77160, 1), (78813, 9618), (92364, 1),
    (96218, 2), (98083, 6737), (99015, 7669), (104100, 8346), (112976, 7864), (115619, 7197), (122720, 7097), (123299, 7410),
    (125974, 9237), (127684, 1)],
  [
    (112, 2), (2896, 6708), (5756, 7675), (11322, 8149), (13628, 8056), (15500, 13430), (16687, 1), (20674, 2),
    (20729, 6716), (22394, 2), (25081, 6938), (25711, 7028), (33595, 8666), (50309, 10775), (53647, 13235), (57406, 7026),
    (73045, 10769), (74193, 2), (76044, 13717), (90382, 9491), (100302, 9492), (105793, 6940), (107559, 7035), (107754, 10836),
    (114598, 1), (117346, 6904), (124543, 7479), (125408, 9594), (126263, 8156), (129621, 7414)],
  [
    (4487, 7421), (6515, 10780), (9416, 9402), (11055, 15161), (15626, 14518), (23399, 12186), (24988, 9911), (28656, 9917),
    (43709, 8662), (43761, 7030), (52690, 9593), (53714, 3), (53847, 10778), (55210, 6749), (76697, 8145), (89382, 2),
    (98404, 3), (109202, 11348), (110548, 8054), (113392, 8761), (113741, 14036), (116441, 6748), (122513, 8753), (126469, 10262),
    (127474, 2), (128946, 7804), (129625, 1)],
  [
    (1615, 5), (9864, 10581), (12752, 10099), (13751, 8338), (15639, 6905), (22164, 6709), (22205, 7992), (25227, 14109),
    (26702, 7385), (27841, 9721), (29063, 1), (30196, 1), (33311, 8053), (39395, 4), (43513, 13427), (46391, 9236),
    (51351, 7800), (56119, 1), (56511, 7314), (60895, 1), (62834, 13817), (72426, 14521), (76354, 8372), (84356, 8049),
    (92245, 7313), (100991, 8145), (103177, 8660), (106718, 1), (106873, 9821), (110888, 7196), (127016, 9109)],
  [
    (3308, 7414), (4871, 7668), (11772, 6745), (13350, 2), (15935, 2), (20053, 8338), (20065, 8055), (20704, 6715),
    (29870, 7034), (30925, 7188), (36919, 9490), (39467, 9885), (41374, 11635), (51007, 6746), (67377, 11221), (72906, 11897),
    (76180, 7671), (92032, 11222), (96752, 8148), (118114, 6550), (120906, 6902), (124239, 1), (126700, 7985)],
  [
    (7195, 1), (7954, 7866), (9301, 8381), (10818, 14514), (11162, 8341), (12518, 12369), (15043, 11357), (21073, 10556),
    (24386, 15636), (37037, 14873), (41361, 9235), (43536, 7031), (44864, 8379), (49754, 1), (49986, 11643), (51787, 7993),
    (55062, 1), (55942, 9624), (65110, 7324), (69940, 8914), (73455, 6557), (74102, 9715), (82187, 1), (93979, 7313),
    (99173, 1), (100388, 6746), (101170, 1), (102548, 7377), (109546, 8660), (117008, 11220), (128463, 14871)],
  [
    (2896, 6551), (9911, 1), (14381, 9593), (16790, 6707), (17818, 6939), (18727, 7672), (20980, 6707), (25420, 6929),
    (26116, 12954), (27212, 7415), (27360, 8153), (36668, 7325), (38473, 2), (39962, 9885), (50441, 7026), (58280, 14713),
    (59736, 8340), (60424, 8916), (64348, 9591), (75325, 10549), (82254, 7377), (83649, 10454), (85277, 8761), (97497, 1),
    (97801, 2), (102330, 6546), (103314, 7090), (104376, 9019), (107253, 12018), (110052, 9395), (114185, 6929), (115968, 9105),
    (118447, 7474), (118562, 13138), (123191, 7197), (123806, 1), (124979, 12762), (126137, 6556), (130490, 7861)]]

set_option maxRecDepth 4096 in
private def certificatePart_13 : List (List (ℕ × ℕ)) := [
  [
    (177, 3), (4942, 7385), (17597, 9147), (18562, 14871), (26817, 10358), (27716, 8665), (29255, 9714), (46922, 9628),
    (47607, 5), (58331, 6746), (58467, 8377), (73996, 6548), (76129, 11350), (77231, 6714), (78360, 7196), (78423, 10289),
    (81511, 11834), (87148, 9011), (88267, 7379), (91412, 14521), (92484, 6938), (92516, 13747), (100421, 7419), (103913, 7035),
    (105494, 8157), (110916, 9595), (113658, 8765), (116083, 8341), (117201, 8157), (122606, 1), (123790, 7670)],
  [
    (9858, 6907), (12424, 6906), (15474, 7384), (21912, 10257), (25112, 15249), (26145, 7412), (37234, 1), (40100, 10265),
    (45298, 9402), (48639, 6), (52881, 6897), (52981, 7319), (58210, 9810), (60301, 6746), (62360, 2), (69431, 6900),
    (70559, 9596), (70948, 14108), (79676, 9397), (87579, 8753), (88930, 10109), (89058, 7666), (93292, 13242), (94371, 15735),
    (96650, 8059), (108854, 7475), (111685, 9395), (118645, 7799), (123054, 7417), (123892, 13657), (129831, 7318)],
  [
    (228, 6905), (547, 1), (9958, 7188), (10958, 7990), (14163, 6737), (21974, 6932), (25063, 8756), (27804, 1),
    (37373, 10264), (40854, 7197), (48511, 6738), (52354, 8152), (59174, 7416), (60457, 6743), (66571, 7793), (67377, 12757),
    (77296, 8051), (77470, 7324), (80221, 8053), (85803, 8753), (88471, 7474), (92929, 14588), (98622, 13149), (99718, 7095),
    (107920, 1), (111733, 10551), (112052, 2), (117527, 10582), (118010, 14137), (123838, 6744), (129730, 7667), (130276, 6746)],
  [
    (11263, 1), (14849, 13717), (41794, 1), (43944, 14134), (51159, 9713), (53207, 8762), (60608, 10299), (63188, 12977),
    (68415, 1), (74478, 12312), (79377, 7997), (84535, 4), (93647, 12956), (102228, 6909), (103767, 7034), (104430, 9106),
    (106475, 7419), (115337, 7996), (116838, 10103), (119485, 7092), (123451, 9628), (123830, 5), (126630, 8151), (129552, 6747)],
  [
    (8056, 13660), (12362, 1), (19304, 14996), (26148, 10363), (29934, 6901), (34095, 2), (36153, 6941), (36866, 6739),
    (37183, 9112), (47254, 7419), (49682, 7671), (54062, 10297), (57092, 6746), (60412, 2), (61532, 2), (66055, 6707),
    (68984, 11348), (72982, 6903), (74128, 8916), (79058, 6547), (79786, 10589), (81297, 9884), (89150, 7669), (91943, 10934),
    (96691, 7867), (96934, 15062), (97624, 7323), (100737, 12945), (103998, 14578), (105539, 2), (109747, 7415), (113203, 11834),
    (121083, 6741), (121909, 6552), (127739, 7869)],
  [
    (1427, 6557), (25818, 15482), (28148, 8152), (44152, 6904), (47913, 9017), (50898, 6553), (54962, 6907), (69861, 13233),
    (71464, 1), (71637, 7414), (79929, 1), (80156, 7413), (89952, 7382), (91152, 6556), (96050, 11505), (107683, 9019),
    (108460, 6738), (119914, 7098), (128429, 12371)],
  [
    (24708, 6713), (26225, 6934), (27477, 6739), (29546, 14106), (31502, 8376), (33838, 9498), (37651, 7097), (38151, 10838),
    (45897, 3), (48082, 13747), (54520, 1), (62920, 7317), (63657, 9718), (63896, 6934), (67137, 7993), (70443, 6545),
    (71720, 7380), (75952, 7411), (77091, 6745), (77706, 7325), (95335, 8925), (95893, 6708), (97848, 7194), (97997, 7380),
    (99211, 8149), (105024, 15255), (105434, 9501), (112114, 9498), (114159, 1), (114818, 7379), (115696, 3), (115925, 12601),
    (125918, 6738)],
  [
    (2567, 12950), (10751, 1), (21633, 10451), (22272, 12985), (29280, 13437), (29443, 7193), (36963, 6900), (42560, 7418),
    (45862, 6707), (54175, 6931), (59064, 7030), (60366, 6932), (67643, 13268), (69799, 7191), (72238, 11517), (75692, 1),
    (80546, 1), (84272, 11733), (85171, 11060), (91885, 12113), (93045, 6937), (94234, 9820), (99426, 8669), (104181, 9400),
    (106653, 8376), (119679, 14043), (127260, 1), (127330, 11638), (129968, 8371)],
  [
    (226, 6548), (5123, 10294), (15134, 6941), (16963, 9395), (18366, 6940), (24598, 11223), (25931, 15069), (26715, 10297),
    (27606, 3), (29657, 14875), (30517, 8151), (43926, 9592), (53295, 6546), (55863, 6938), (56314, 1), (62248, 6898),
    (65015, 7860), (65952, 3), (66501, 7194), (68437, 11836), (70172, 4), (77757, 11729), (80182, 6709), (83079, 1),
    (85635, 8370), (85747, 13267), (94438, 7319), (98358, 10294), (103335, 9017), (108485, 13238), (109001, 7676), (109327, 10263),
    (115164, 7416), (120422, 11738), (122087, 1), (124946, 6552), (126264, 7094)],
  [
    (645, 1), (966, 7313), (8521, 9393), (10713, 7029), (14025, 1), (16078, 3), (26312, 9016), (30417, 7036),
    (33591, 4), (35604, 7189), (46986, 11899), (49684, 7), (50584, 15732), (50772, 8051), (53303, 10268), (53660, 7868),
    (63636, 6900), (67348, 12946), (67989, 13142), (68218, 7796), (72392, 10301), (73150, 1), (75380, 1), (78799, 13813),
    (82662, 7665), (84675, 8668), (90417, 6712), (94117, 8058), (104293, 9882), (104770, 7419), (105979, 9010), (107164, 7035),
    (110572, 3), (112590, 7384), (119988, 1), (123929, 1), (124098, 8340), (128749, 1), (129615, 15633)],
  [
    (3972, 6932), (8791, 3), (18981, 7320), (21702, 9723), (28963, 7034), (30985, 11350), (36805, 1), (40478, 12024),
    (44311, 9585), (45290, 11833), (52024, 11893), (54983, 8349), (57980, 8369), (60519, 6903), (60599, 12596), (61766, 7989),
    (64048, 7482), (67556, 10775), (77250, 9621), (77615, 9875), (79862, 9714), (81180, 8345), (81276, 1), (86967, 12113),
    (88939, 6929), (95174, 7481), (95870, 13436), (101640, 6897), (112176, 12182), (112762, 12381), (115960, 11226), (119345, 6747),
    (124873, 9717), (126368, 8154), (129677, 7986), (130818, 7480)],
  [
    (5355, 6551), (8252, 8342), (8295, 8759), (9137, 6933), (19458, 9402), (21592, 8762), (22029, 7320), (25250, 7418),
    (26590, 6900), (28364, 6932), (28818, 7793), (29186, 9244), (32827, 8049), (33033, 8153), (34766, 10935), (36484, 7098),
    (45392, 1), (46673, 7098), (49182, 1), (50562, 6547), (54362, 8755), (55310, 9619), (64336, 7800), (65523, 7483),
    (66309, 1), (77722, 7988), (83098, 1), (86407, 7100), (86666, 1), (94039, 8156), (105033, 9623), (108426, 9500),
    (109553, 9018), (112539, 8757), (113827, 1), (114360, 11898), (116548, 7415), (120188, 13755), (120821, 2)]]

set_option maxRecDepth 4096 in
private def certificatePart_14 : List (List (ℕ × ℕ)) := [
  [
    (1006, 14137), (4747, 9586), (13142, 9010), (14537, 7029), (14576, 11734), (16157, 7195), (24358, 1), (24788, 7096),
    (28873, 9624), (40416, 4), (46935, 13265), (48087, 7188), (49673, 12024), (50231, 5), (54135, 8657), (55533, 9911),
    (55569, 10843), (58088, 12125), (58112, 8146), (65559, 7997), (67562, 1), (68001, 10937), (68981, 2), (77222, 11517),
    (91392, 4), (92068, 7101), (92436, 7677), (99001, 8151), (100477, 15160), (101464, 7413), (105149, 6552), (105587, 8348),
    (106675, 7420), (116021, 6706), (116109, 8343), (127608, 12755), (128234, 7868)],
  [
    (3367, 7409), (3462, 14709), (5182, 9014), (6188, 10294), (14695, 3), (18883, 9499), (42580, 6712), (50302, 7029),
    (52545, 9821), (53139, 7026), (59801, 7412), (61337, 7101), (71588, 8146), (73908, 7993), (75411, 6748), (76014, 4),
    (80392, 6746), (81740, 7987), (83704, 14034), (91677, 6745), (91840, 7667), (95268, 11219), (95624, 6709), (96694, 6899),
    (96761, 7863), (104873, 7092), (107362, 8338), (108130, 10586), (110262, 10456), (117118, 10357), (121553, 7197), (129606, 1)],
  [
    (2027, 7090), (3390, 15066), (3531, 1), (5380, 7031), (14074, 12120), (25152, 8669), (31807, 6931), (35047, 12022),
    (44821, 6748), (48266, 12762), (53979, 7188), (56181, 2), (60127, 7089), (62966, 7100), (66222, 2), (69871, 10362),
    (80117, 13430), (80496, 7675), (86936, 13660), (88950, 6939), (89298, 6941), (90582, 9403), (93100, 2), (93254, 7414),
    (100380, 10102), (109177, 8145), (113633, 9016), (117733, 13814), (120286, 7863), (127323, 2), (127349, 6737), (130310, 15965)],
  [
    (1566, 6709), (2227, 10557), (7976, 10098), (8138, 1), (14462, 10579), (16516, 15063), (16610, 9620), (17676, 8759),
    (24621, 7477), (29747, 8915), (31944, 7863), (35526, 10773), (41086, 11893), (45156, 10774), (49512, 1), (52812, 7185),
    (54432, 10289), (61306, 11508), (75619, 11637), (83070, 7665), (89938, 9911), (89996, 6737), (100012, 7483), (109797, 6554),
    (110947, 11066), (115334, 1), (119844, 10549), (121298, 7859), (124530, 1)],
  [
    (4757, 4), (6449, 12380), (9457, 13240), (12614, 8153), (15344, 6737), (20791, 9015), (21608, 6937), (29285, 12596),
    (34740, 7098), (37337, 7798), (44252, 6549), (46287, 6551), (47990, 7478), (52812, 2), (53849, 8380), (54263, 7377),
    (66088, 10099), (67718, 12027), (68914, 6556), (71373, 7100), (74056, 8348), (74829, 8151), (79790, 7100), (95945, 7193),
    (97819, 9621), (106776, 7196), (106816, 9496), (109093, 8349), (109184, 9401), (114293, 1), (117679, 7197), (124962, 2)],
  [
    (997, 6934), (1484, 9238), (11230, 8659), (20624, 8663), (26931, 7477), (29889, 6), (31689, 10939), (36938, 12114),
    (37878, 10267), (40937, 14872), (40998, 6747), (49075, 7799), (52087, 9237), (54624, 7032), (55407, 9909), (60390, 8917),
    (66922, 7101), (67751, 9394), (70626, 1), (71680, 10257), (75129, 9142), (81279, 7798), (85072, 8761), (90640, 6740),
    (94775, 9908), (94920, 12600), (95587, 11069), (99473, 7026), (104160, 1), (104505, 10581), (107089, 10580), (108957, 7195),
    (109481, 1), (111387, 1), (112310, 9012), (125348, 9589), (126403, 11510)],
  [
    (2452, 2), (6397, 13432), (6502, 12029), (15434, 9241), (15677, 7192), (22800, 8755), (25799, 6902), (28065, 12753),
    (33396, 5), (35124, 14705), (36647, 6551), (44506, 6899), (44597, 11641), (50430, 1), (54685, 8345), (60077, 6933),
    (64661, 2), (66438, 9717), (69790, 1), (76609, 8663), (79070, 7802), (82669, 7196), (88619, 9401), (89461, 1),
    (94124, 6547), (95579, 2), (97642, 9809), (100513, 7416), (102323, 2), (113076, 13140), (117423, 11357), (120920, 12380),
    (120994, 10293), (126388, 9713), (127564, 9817)],
  [
    (957, 6747), (1113, 7474), (3795, 7860), (4234, 7994), (8961, 8342), (20875, 6712), (22458, 9593), (22802, 9146),
    (24052, 6555), (25010, 11889), (29603, 7419), (31528, 8378), (32192, 9397), (32202, 7189), (36598, 9107), (41356, 11889),
    (43280, 8666), (44798, 10939), (46351, 7413), (50375, 10356), (54167, 1), (54602, 7985), (57995, 7388), (61596, 8348),
    (62474, 13236), (65918, 6908), (77089, 7386), (84732, 9238), (85956, 7865), (88223, 9236), (97348, 7677), (104231, 7868),
    (108761, 7190), (108894, 10459), (109066, 6939), (115837, 9114), (120952, 11898), (123818, 10589), (124695, 6740), (130586, 15869)],
  [
    (2737, 9591), (4271, 14107), (8421, 9147), (11452, 1), (15101, 13660), (16805, 7413), (34332, 7093), (37250, 1),
    (38187, 7097), (39146, 10780), (48277, 7186), (48717, 12311), (50259, 7420), (53202, 9884), (54545, 12024), (61321, 8381),
    (70666, 12755), (77014, 13271), (77583, 8918), (80339, 6901), (82833, 9398), (90198, 10101), (97320, 8759), (100893, 8660),
    (105554, 3), (106582, 9586), (111514, 13237), (111976, 6547), (115238, 10459), (120451, 11351), (123087, 7484), (123339, 1)],
  [
    (321, 7194), (1926, 6938), (9758, 13273), (18262, 14875), (19907, 6555), (20297, 9236), (24320, 6552), (27563, 7992),
    (27928, 9716), (29766, 13816), (30175, 1), (30440, 9809), (34430, 9500), (37742, 7320), (38061, 1), (39432, 7804),
    (43266, 1), (53492, 9393), (55890, 7864), (68176, 7031), (69183, 12986), (81488, 6738), (82605, 15731), (95881, 1),
    (108016, 7476), (108683, 7377), (110879, 8051), (113356, 9725), (114319, 7864), (116552, 8148), (125031, 7672), (129018, 6930)],
  [
    (3911, 6717), (4086, 6738), (8753, 8373), (9369, 9499), (9573, 12314), (12061, 6749), (12872, 11635), (18324, 8148),
    (25155, 1), (39391, 12369), (39873, 7090), (42712, 10356), (50555, 2), (53566, 6715), (53825, 12121), (56226, 3),
    (68579, 6545), (69392, 10780), (71561, 3), (72626, 2), (86075, 11738), (86635, 15862), (97644, 11829), (100019, 7415),
    (101553, 15476), (104674, 10295), (106931, 9109), (125892, 2), (130411, 1)],
  [
    (374, 7197), (1221, 15252), (4974, 10578), (14211, 6706), (18041, 9244), (27063, 6739), (31080, 10268), (34318, 1),
    (42743, 9243), (43186, 1), (44281, 7388), (47906, 10295), (51604, 10932), (53909, 7414), (56909, 13271), (59020, 8056),
    (60346, 3), (69700, 6552), (71056, 2), (85115, 7413), (89433, 1), (95402, 2), (104428, 1), (105093, 7094),
    (107356, 7996), (108469, 2), (110808, 2), (112271, 14708), (123150, 7383), (124744, 2), (125666, 6748), (127430, 2)]]

set_option maxRecDepth 4096 in
private def certificatePart_15 : List (List (ℕ × ℕ)) := [
  [
    (3972, 7321), (10467, 7031), (12258, 6740), (20089, 8666), (21199, 9879), (22090, 7475), (25493, 1), (25539, 9393),
    (26972, 8379), (27563, 7477), (30093, 8341), (32682, 7419), (36075, 7192), (37292, 7314), (39471, 8341), (46471, 8759),
    (53358, 15733), (55784, 8665), (63281, 9493), (64428, 2), (65299, 12375), (82356, 9138), (89107, 8337), (93057, 9402),
    (94092, 9586), (100680, 1), (103097, 1), (119151, 10264), (124418, 6706), (128545, 7667), (129600, 12312), (131042, 7033)],
  [
    (5392, 6709), (18359, 12028), (22200, 8379), (36825, 7319), (36963, 10261), (41373, 7188), (43872, 6902), (44196, 10293),
    (48440, 8925), (56017, 9237), (57467, 6941), (69328, 2), (70436, 9810), (74511, 7802), (78497, 9819), (85987, 9719),
    (91959, 14101), (97847, 10106), (102800, 6935), (107623, 11739), (108941, 7097), (112420, 8151), (116459, 1), (122757, 7485),
    (123570, 8660), (123823, 1), (130937, 6715)],
  [
    (195, 10257), (2621, 8375), (2806, 11217), (7112, 7868), (7812, 6746), (9100, 10264), (13466, 1), (15168, 7797),
    (15660, 2), (15835, 8145), (16988, 8346), (22120, 11514), (22950, 6739), (23414, 7090), (28221, 14034), (32049, 12952),
    (34951, 7793), (35903, 8662), (45409, 6740), (47367, 7378), (49304, 9395), (53600, 7804), (61829, 3), (62257, 6941),
    (68816, 6548), (69076, 7192), (83110, 9017), (83141, 7325), (85467, 11835), (91511, 9816), (99204, 4), (109801, 8657),
    (118211, 12986), (125453, 7195)],
  [
    (3894, 10456), (8898, 1), (9565, 7089), (11510, 7993), (12477, 6932), (18474, 11645), (23230, 7858), (23483, 7801),
    (29545, 10557), (30388, 7869), (37301, 10556), (42261, 6903), (42775, 7473), (50802, 12122), (51326, 9723), (51570, 6706),
    (53066, 7382), (56294, 1), (59168, 7990), (63881, 14865), (65812, 9242), (71834, 7193), (73772, 13752), (74964, 8756),
    (81379, 7316), (81555, 8147), (82299, 1), (83847, 10293), (91552, 8657), (96978, 7193), (98796, 9016), (99118, 9009),
    (101067, 6933), (104417, 6741), (112474, 6556), (119808, 12027)],
  [
    (5783, 13651), (20361, 8663), (25191, 2), (28312, 11729), (31123, 7796), (31729, 14098), (43079, 14870), (43648, 10931),
    (53665, 10460), (57427, 9397), (81723, 6712), (83615, 1), (89648, 7101), (99049, 8), (99515, 7997), (101164, 11505),
    (103067, 11354), (107490, 6708), (108043, 10929), (110026, 7101), (115144, 7382), (116275, 12373), (116756, 7667), (125415, 10774),
    (126534, 11729), (126572, 7475)],
  [
    (1810, 8923), (4014, 1), (17067, 7666), (18571, 6545), (21777, 1), (29105, 14997), (34473, 9724), (40755, 3),
    (41724, 9020), (42884, 6743), (48393, 9496), (50187, 12369), (55164, 8660), (63607, 1), (65033, 7675), (81412, 14585),
    (83049, 8669), (90255, 11828), (93124, 7484), (98437, 10457), (98786, 13649), (121281, 7094)],
  [
    (5037, 10461), (8477, 6), (12286, 6899), (14853, 1), (24035, 9242), (28466, 2), (29256, 7800), (32195, 8150),
    (32804, 7409), (33363, 13431), (35679, 10359), (36501, 7185), (38952, 15002), (39680, 13265), (40344, 8050), (44996, 1),
    (46115, 10774), (50408, 6941), (57136, 8150), (72189, 10931), (96536, 7099), (97826, 6749), (106653, 1), (111435, 9105),
    (113482, 14201), (120480, 7188)],
  [
    (785, 6553), (9156, 8343), (10616, 1), (24501, 11357), (25511, 1), (25642, 6901), (27558, 6548), (42049, 9879),
    (49247, 7315), (50682, 8754), (56170, 14132), (58367, 13137), (62818, 9147), (67303, 13754), (69389, 8340), (73956, 13747),
    (77052, 7193), (77395, 7797), (77537, 10293), (82977, 13173), (83584, 9140), (86358, 6705), (93958, 6710), (95893, 11347),
    (96046, 7795), (96807, 6709), (97287, 6933), (100116, 8369), (104884, 9818), (107899, 14523), (111067, 6898), (117941, 10581),
    (128840, 1), (128938, 7185)],
  [
    (269, 7677), (1053, 1), (2757, 8371), (8254, 7380), (8746, 7090), (14294, 7416), (17408, 7862), (18360, 6745),
    (19596, 8344), (22608, 12178), (24828, 6748), (27761, 8346), (33614, 8371), (35012, 6709), (46029, 6901), (47346, 9021),
    (48086, 8149), (56941, 8913), (61556, 13723), (69742, 10109), (70096, 9499), (86843, 9396), (88459, 8758), (99476, 8153),
    (107288, 12316), (112942, 7869), (115974, 12957), (122746, 10109), (126051, 2)],
  [
    (4215, 7665), (6600, 9145), (7336, 10106), (11912, 7099), (13132, 9143), (16344, 8920), (28149, 9242), (31048, 11835),
    (31714, 11351), (47078, 1), (47241, 15732), (48362, 6933), (49606, 7384), (51515, 7315), (53795, 2), (61497, 15640),
    (61798, 7034), (69409, 6550), (73476, 6933), (78283, 7416), (78894, 7484), (81854, 1), (84955, 7418), (88272, 7378),
    (90584, 10583), (90882, 1), (92999, 9593), (97030, 10258), (98726, 6742), (101946, 6553), (103950, 6707), (104480, 11347),
    (104602, 8145), (104656, 9243), (110628, 11221), (113245, 7481), (114009, 9011), (117931, 9494), (120920, 1), (122629, 7868),
    (126353, 3), (129619, 3), (130292, 2)],
  [
    (10921, 7033), (10958, 6931), (14268, 6740), (22373, 8061), (23219, 7990), (28497, 8156), (30939, 11219), (33891, 7027),
    (37195, 6712), (39060, 8669), (42860, 9147), (42918, 6705), (49320, 2), (56898, 7993), (58810, 1), (64486, 6547),
    (67646, 8150), (67744, 12311), (71392, 7474), (76276, 3), (78649, 10257), (79883, 6743), (81110, 7192), (83057, 7869),
    (104414, 8662), (111360, 7670), (121388, 7035), (124370, 6557), (129743, 14129)],
  [
    (227, 11825), (1622, 7324), (5101, 11222), (7509, 11641), (7608, 14196), (11134, 13657), (11537, 7867), (11755, 10772),
    (16383, 6933), (23678, 9137), (24561, 8666), (33229, 9815), (34977, 6938), (37622, 7861), (39613, 9399), (44862, 14196),
    (48005, 13752), (48101, 13147), (60231, 1), (66524, 8057), (77483, 2), (78860, 2), (80465, 1), (83429, 3),
    (84682, 9588), (87619, 9237), (90017, 8374), (100683, 7033), (109970, 9587), (110132, 9627), (112336, 7034), (114027, 1),
    (123535, 7985), (126236, 15542), (126566, 7992), (130253, 7185)]]

set_option maxRecDepth 4096 in
private def certificatePart_16 : List (List (ℕ × ℕ)) := [
  [
    (6341, 14104), (10992, 7479), (16069, 6743), (17299, 9628), (25291, 7324), (30203, 1), (40202, 6930), (42123, 7389),
    (43183, 6548), (46721, 7383), (46780, 7794), (48175, 7801), (49315, 9877), (50102, 6741), (56912, 10357), (59685, 13437),
    (78016, 3), (80797, 7388), (81548, 9141), (85494, 9821), (101008, 7796), (104825, 9884), (106379, 11896), (107121, 3),
    (107272, 1), (112370, 10263), (112822, 8157), (119397, 12948), (129143, 7479)],
  [
    (6344, 13267), (16929, 13717), (17823, 6717), (18896, 6931), (21747, 1), (26911, 9144), (31800, 8381), (33691, 9624),
    (40505, 1), (44257, 7386), (46300, 8370), (46770, 6902), (49555, 9013), (51223, 1), (52461, 7989), (54607, 9911),
    (57858, 2), (74418, 7867), (74631, 9012), (76315, 1), (77938, 7036), (78694, 13650), (86585, 13816), (99986, 6714),
    (101385, 10355), (103110, 7383), (105766, 14514), (105940, 7985), (109623, 6714), (113855, 11896), (116966, 7858), (120148, 8760),
    (130899, 8059)],
  [
    (773, 5), (1810, 9234), (3690, 4), (6325, 6712), (16942, 8666), (21011, 6546), (27265, 7191), (29360, 10362),
    (31642, 1), (31703, 8669), (34144, 6903), (36881, 12179), (37920, 7029), (39335, 1), (40030, 10459), (45542, 6709),
    (45655, 10776), (56327, 2), (59641, 2), (61719, 7798), (63643, 6550), (66692, 6905), (68218, 11636), (74143, 9113),
    (79015, 7), (85799, 11825), (87366, 7478), (93465, 3), (93474, 9009), (95243, 7186), (110326, 9010), (111633, 13269),
    (113292, 8375), (113335, 8764), (114195, 6707), (117315, 9242), (117693, 7186), (119454, 3), (119702, 7101), (121817, 15539),
    (122067, 8342), (127656, 11834)],
  [
    (31888, 6902), (43634, 6903), (44145, 10772), (47062, 13239), (47108, 7796), (50681, 1), (54375, 8919), (59062, 14580),
    (65042, 7677), (69897, 12763), (69911, 11508), (75484, 11348), (76606, 9907), (85712, 10108), (86907, 10265), (88005, 10843),
    (97328, 8057), (98532, 3), (102917, 7322), (107579, 6741), (108913, 9108), (113118, 6548), (115671, 6711), (118366, 7097),
    (119851, 10259), (120527, 7094), (121162, 10940), (130839, 1)],
  [
    (13912, 9014), (16994, 9405), (20241, 10295), (20617, 9627), (35328, 6934), (36636, 7029), (43684, 6906), (44659, 7185),
    (45043, 8054), (45359, 13654), (46088, 4), (51536, 10548), (56374, 11835), (66059, 7418), (75397, 6901), (77379, 11637),
    (81954, 6749), (85925, 6743), (96258, 1), (97057, 7385), (104931, 6740), (125880, 9724), (125941, 15158), (127186, 7028),
    (127725, 7323)],
  [
    (98, 8150), (460, 9724), (655, 15251), (1974, 9498), (6462, 7672), (7452, 13723), (26849, 10937), (33993, 2),
    (34741, 9722), (45500, 8055), (47340, 7197), (57954, 6738), (60402, 6705), (67205, 1), (68985, 15543), (71231, 9908),
    (76901, 2), (85156, 1), (106806, 7868), (114138, 7037), (123900, 10453), (124005, 10587), (128047, 9820)],
  [
    (3026, 6709), (18126, 7186), (23343, 10361), (24042, 8155), (27808, 1), (33352, 1), (33484, 2), (35694, 7197),
    (37940, 7478), (42810, 3), (44982, 8664), (47573, 7865), (52493, 7386), (57475, 12114), (57691, 9238), (59560, 7028),
    (73119, 11835), (75047, 1), (75587, 8667), (79472, 6903), (92228, 6749), (94869, 6746), (99234, 7192), (99728, 12017),
    (101216, 7389), (104598, 2), (119770, 9243), (129713, 8049)],
  [
    (11761, 6902), (11798, 8661), (17621, 9149), (28565, 1), (38925, 1), (51361, 7868), (56060, 7377), (59834, 10291),
    (68504, 14580), (70605, 9145), (71445, 10930), (71758, 4), (73082, 9397), (80838, 7412), (83207, 8757), (83892, 1),
    (87937, 6749), (89265, 6705), (97644, 6738), (100559, 6744), (100834, 9108), (102128, 1), (103334, 1), (106155, 6746),
    (109537, 3), (111246, 9493), (113362, 3), (117799, 7859), (119260, 7100), (122979, 7313), (125545, 6902), (127806, 14872)],
  [
    (776, 14135), (4516, 10296), (27311, 2), (30592, 9724), (31219, 10260), (37551, 8380), (38388, 6905), (53226, 15484),
    (57348, 6941), (60878, 2), (61894, 9404), (65524, 7089), (65853, 8343), (66365, 1), (70365, 6938), (71145, 7319),
    (73525, 7409), (73882, 7377), (76122, 10931), (78186, 9622), (83517, 8663), (91017, 7091), (94170, 7793), (98677, 1),
    (100622, 11894), (101340, 7090), (103552, 3), (103636, 1), (104003, 8370), (118658, 7031), (120995, 8919), (125817, 11833),
    (126002, 12306), (128135, 6902), (128622, 7097)],
  [
    (494, 6941), (5194, 7195), (5368, 11736), (7292, 3), (10598, 11057), (15298, 7095), (23524, 10358), (26730, 8149),
    (29041, 2), (40484, 1), (47647, 11219), (52395, 1), (62234, 7476), (64309, 11729), (69412, 13654), (76627, 2),
    (77272, 10778), (78681, 7482), (80272, 6556), (81346, 11733), (86765, 9620), (87237, 7026), (90783, 1), (91122, 1),
    (95442, 1), (96118, 6899), (104876, 8760), (107994, 7383), (113179, 8051), (113460, 7381), (113750, 7484), (115977, 8668),
    (125744, 2)],
  [
    (9824, 1), (14350, 2), (17716, 6707), (17785, 9394), (17895, 9241), (25184, 6745), (27760, 12183), (30476, 10577),
    (38542, 1), (42204, 7189), (52260, 7478), (54264, 9725), (54281, 11062), (61491, 6706), (67565, 8049), (80135, 11058),
    (80706, 13143), (84710, 6737), (88809, 8050), (103932, 8147), (112890, 1), (119039, 7034), (121377, 9106), (124973, 11351),
    (126506, 9138), (127800, 7480), (129580, 8924), (129916, 6715), (130989, 11833)],
  [
    (713, 7092), (1646, 7324), (12250, 6900), (16859, 9810), (26681, 14132), (29476, 8054), (30428, 1), (30959, 5),
    (31371, 13430), (49450, 10556), (53048, 8923), (53590, 6934), (61769, 7475), (64745, 8923), (65090, 15156), (68150, 6904),
    (69873, 10457), (71021, 13651), (74068, 7798), (75342, 1), (79767, 7676), (80468, 9489), (80868, 10934), (83769, 7481),
    (90461, 6940), (96487, 6714), (104376, 3), (112904, 10578), (117048, 15061), (119050, 14705), (120177, 10103), (124678, 2)]]

set_option maxRecDepth 4096 in
private def certificatePart_17 : List (List (ℕ × ℕ)) := [
  [
    (5586, 11642), (5922, 1), (9583, 9234), (10342, 10547), (14570, 6898), (16195, 1), (18972, 9875), (23831, 8765),
    (28706, 6901), (31590, 9499), (33708, 6934), (35363, 1), (35387, 6739), (39870, 11347), (41898, 6931), (43568, 6747),
    (46819, 9879), (48334, 14589), (49488, 11512), (50561, 6746), (53569, 6900), (55168, 6905), (61550, 2), (61672, 6546),
    (63464, 9622), (70188, 1), (71905, 7412), (79503, 7421), (79962, 7799), (80779, 7025), (82983, 15478), (86629, 7195),
    (92574, 9110), (92793, 7676), (96956, 7195), (98508, 8340), (99666, 9591), (110570, 11893), (114092, 12179), (114244, 11509),
    (115311, 9236), (116416, 9620), (120604, 6937)],
  [
    (4982, 6553), (8963, 7037), (11301, 7671), (15345, 7799), (21231, 9144), (26326, 9112), (27382, 8757), (33559, 2),
    (34013, 7032), (36078, 12118), (36204, 6936), (37065, 7090), (44631, 7377), (46997, 12381), (48403, 6749), (48753, 1),
    (50037, 7801), (55576, 12753), (58482, 3), (63906, 15162), (72645, 7032), (76939, 6907), (79022, 9498), (84629, 8372),
    (86166, 9913), (86931, 15003), (94427, 10781), (105765, 1), (114755, 7798), (116603, 1), (116635, 1), (117537, 11508),
    (121615, 1), (121894, 8914), (122529, 7484), (128590, 9628), (129763, 10364)],
  [
    (7264, 7189), (11397, 7034), (12111, 15478), (15754, 9622), (17320, 10300), (18683, 7414), (20477, 7032), (23827, 6713),
    (30776, 6548), (33336, 8669), (33390, 8371), (39789, 8338), (41108, 9117), (41831, 13235), (45970, 6555), (46182, 6740),
    (48750, 7867), (49712, 7092), (53655, 6552), (54730, 1), (55217, 9140), (56602, 7996), (59110, 6714), (60453, 9395),
    (62211, 7379), (65111, 9714), (65569, 6715), (67136, 13650), (76085, 13143), (79467, 13753), (85412, 6557), (87539, 7867),
    (91212, 9714), (95452, 12182), (105798, 7091), (113517, 8921), (114147, 7865), (114887, 7319), (122852, 7387)],
  [
    (2341, 13137), (3951, 14045), (5662, 8372), (8294, 8921), (26006, 6930), (35785, 7316), (38953, 7035), (40245, 6936),
    (43696, 15064), (52454, 7672), (53410, 2), (54483, 12986), (60460, 10293), (64183, 9722), (64459, 6706), (65738, 7096),
    (71865, 6709), (74685, 6941), (77174, 8145), (83556, 7858), (85122, 12305), (91904, 12019), (92520, 7192), (97173, 9625),
    (97258, 8345), (105772, 9496), (106407, 4), (107271, 7091), (114820, 12023), (115226, 14517), (120823, 14104), (121416, 7988),
    (122673, 8346), (123227, 9110), (127407, 7089), (128638, 7029), (128856, 1)],
  [
    (11090, 6554), (14818, 12022), (18935, 7318), (34391, 11352), (38412, 6545), (42555, 7858), (45038, 6714), (51271, 13658),
    (52010, 1), (52731, 1), (54355, 8146), (67743, 6712), (69284, 6940), (73458, 7027), (82620, 7990), (89242, 10584),
    (90191, 1), (90225, 7091), (96715, 15156), (101712, 1), (106835, 9108), (114302, 8148), (116293, 1), (117164, 7415),
    (118607, 9242), (120246, 15738), (125823, 7187), (127070, 1), (130915, 7802)],
  [
    (7564, 2), (11507, 6743), (16318, 7382), (28502, 7315), (30899, 9402), (31487, 8657), (31908, 13721), (32420, 7380),
    (41363, 7096), (41804, 2), (47959, 12946), (53212, 12314), (54511, 7095), (56659, 2), (57017, 9493), (65813, 9907),
    (67100, 8375), (68333, 9878), (69450, 10835), (79167, 6557), (79332, 6550), (79521, 6717), (84520, 7313), (89046, 7196),
    (92507, 9145), (93890, 14198), (94451, 7194), (100091, 6554), (104300, 7477), (110970, 1), (114374, 13180), (121675, 15156),
    (126288, 9491)],
  [
    (8800, 1), (10120, 14034), (16282, 8667), (31048, 6932), (33089, 7092), (39261, 7992), (46242, 9239), (61178, 2),
    (63708, 8054), (64738, 7190), (76698, 1), (80352, 8664), (89461, 7796), (91164, 9489), (96378, 7318), (98065, 10585),
    (100426, 15162), (106214, 6555), (113053, 7862), (116390, 11221), (120144, 8373), (124345, 7384), (125350, 6934), (126829, 6),
    (130331, 12985)],
  [
    (3039, 7324), (7859, 8762), (11408, 12596), (13015, 4), (15666, 9235), (18724, 8340), (20037, 9115), (22359, 9499),
    (23623, 9593), (26532, 6545), (28157, 6740), (29168, 10935), (31761, 2), (34040, 15003), (35192, 9018), (35224, 8756),
    (38680, 7669), (42164, 12309), (43146, 6906), (50625, 6931), (53825, 9021), (54723, 10356), (68773, 6903), (70534, 8052),
    (80007, 8913), (84691, 6554), (96092, 1), (96966, 7091), (105340, 8763), (113303, 2), (116650, 8155), (121336, 11892),
    (130323, 6900)],
  [
    (11782, 9010), (14268, 8763), (16269, 6935), (17731, 6901), (32133, 7031), (35614, 8657), (38034, 6557), (39976, 11734),
    (44959, 7474), (48003, 8050), (49040, 7409), (49766, 13718), (55346, 9143), (58320, 3), (62497, 7480), (63946, 6552),
    (67283, 9394), (74604, 9722), (75418, 6550), (90083, 7196), (91859, 10296), (93032, 7419), (95115, 2), (96855, 7093),
    (100956, 15068), (112384, 7869), (115337, 12025), (119786, 7481), (120823, 9717), (127085, 7035), (128953, 15864)],
  [
    (1874, 6709), (5597, 4), (6847, 8049), (9681, 6556), (15155, 13754), (21135, 14866), (29510, 9234), (32747, 9115),
    (36673, 8371), (50698, 8375), (55004, 11512), (57156, 6903), (63327, 7027), (64513, 9619), (65999, 6905), (68295, 12185),
    (69915, 7092), (75533, 4), (79960, 7322), (81786, 1), (85134, 1), (86159, 13810), (89315, 1), (92034, 6937),
    (93148, 10776), (105937, 9721), (107370, 6904), (107886, 10557), (108466, 9813), (109611, 14201), (113451, 1), (113916, 6712),
    (114463, 15731), (123070, 9140), (126374, 1), (128785, 6547), (129004, 4), (129510, 12025)],
  [
    (4187, 9588), (19281, 8348), (21725, 6555), (23156, 6740), (24458, 7197), (25830, 7093), (31678, 1), (35498, 7),
    (44236, 6932), (48746, 15162), (56623, 7319), (68236, 10362), (71060, 10301), (71725, 1), (72689, 2), (73141, 9146),
    (74387, 9401), (76825, 6738), (79313, 6906), (91478, 3), (97554, 9624), (102225, 10548), (104444, 1), (108081, 9016),
    (111399, 10781), (114242, 14713), (116246, 9911), (118654, 1), (122463, 10780), (122525, 15858), (122786, 7860), (128038, 6938)],
  [
    (4918, 9110), (6926, 7037), (7608, 1), (11106, 7797), (17225, 14715), (17428, 1), (22963, 10102), (25910, 1),
    (28171, 9021), (37886, 7803), (42310, 6707), (45989, 6715), (49370, 13277), (50304, 7862), (50310, 8379), (60838, 6749),
    (62395, 8148), (62407, 9594), (67204, 8756), (72873, 2), (86163, 12764), (97148, 4), (100937, 12947), (104616, 7989),
    (109856, 6743), (114858, 2), (118620, 7805), (122231, 1), (126722, 7090), (129495, 9396)]]

private def certificate : List (List (ℕ × ℕ)) := [
  certificatePart_0, certificatePart_1, certificatePart_2, certificatePart_3, certificatePart_4, certificatePart_5,
  certificatePart_6, certificatePart_7, certificatePart_8, certificatePart_9, certificatePart_10, certificatePart_11,
  certificatePart_12, certificatePart_13, certificatePart_14, certificatePart_15, certificatePart_16, certificatePart_17].flatten

-- 216 rows, 71 mask moduli, 7094 witnesses including 1171 Fermat.

private theorem exp_range {k : ℕ} (hk : k ∈ exponents) : 1 ≤ k ∧ k ≤ 13 := by
  rw [exponents, List.mem_range'] at hk
  omega

private theorem prime_value_mod_ne_zero {p q k : ℕ} (h : IsStart 12 p) (hq : 2 ≤ q)
    (hp : q < p) (hk : k ∈ exponents) : value p k % q ≠ 0 := by
  intro hz
  obtain ⟨hlo, hhi⟩ := exp_range hk
  have he := (Nat.dvd_prime_two_le (h k hlo hhi) hq).1 (Nat.dvd_of_mod_eq_zero hz)
  unfold value at he
  omega

private theorem small_wheel_mod (p q : ℕ) (h : IsStart 12 p) (hq : 2 ≤ q) (hp : q < p)
    (hcover : (List.range q).all (fun r =>
      (r == 2147 % q) || exponents.any (fun k => (r + shift k) % q == 0)) = true) :
    p ≡ 2147 [MOD q] := by
  have hr := Nat.mod_lt p (by omega : 0 < q)
  have hc := List.all_eq_true.mp hcover (p % q) (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hc
  rcases hc with he | ⟨k, hk, he⟩
  · exact he
  · exfalso
    apply prime_value_mod_ne_zero h hq hp hk
    unfold value
    rw [Nat.mod_add_mod] at he
    exact he

private theorem start_on_wheel (p : ℕ) (h : IsStart 12 p) : ∃ t, p = wheel t := by
  by_cases hp : 13 < p
  · have h2 := small_wheel_mod p 2 h (by decide) (by omega) (by decide)
    have h3 := small_wheel_mod p 3 h (by decide) (by omega) (by decide)
    have h5 := small_wheel_mod p 5 h (by decide) (by omega) (by decide)
    have h11 := small_wheel_mod p 11 h (by decide) (by omega) (by decide)
    have h13 := small_wheel_mod p 13 h (by decide) (by omega) (by decide)
    have h6 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).1 ⟨h2, h3⟩
    have h30 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 6 5)).1 ⟨h6, h5⟩
    have h330 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 11)).1 ⟨h30, h11⟩
    have h4290 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 330 13)).1 ⟨h330, h13⟩
    change p % 4290 = 2147 at h4290
    refine ⟨p / 4290, ?_⟩
    have hd := Nat.mod_add_div p 4290
    simpa [wheel, h4290] using hd.symm
  · exfalso
    interval_cases p
    · exact (by decide : ¬ (value 0 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 1 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 2 2).Prime) (h 2 (by decide) (by decide))
    · exact (by decide : ¬ (value 3 3).Prime) (h 3 (by decide) (by decide))
    · exact (by decide : ¬ (value 4 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 5 5).Prime) (h 5 (by decide) (by decide))
    · exact (by decide : ¬ (value 6 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 7 2).Prime) (h 2 (by decide) (by decide))
    · exact (by decide : ¬ (value 8 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 9 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 10 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 11 4).Prime) (h 4 (by decide) (by decide))
    · exact (by decide : ¬ (value 12 1).Prime) (h 1 (by decide) (by decide))
    · exact (by decide : ¬ (value 13 2).Prime) (h 2 (by decide) (by decide))

private theorem excluded_bit {a q inv r : ℕ} (hq : 0 < q) (ks : List ℕ)
    (h : (excludedMask a q inv ks).testBit r = true) :
    r < q ∧ ∃ k ∈ ks, value (rowStart a r) k % q = 0 := by
  induction ks with
  | nil => simp [excludedMask] at h
  | cons k ks ih =>
    change (if value (rowStart a (forbidden a q inv k)) k % q = 0 then
      (1 <<< forbidden a q inv k) ||| excludedMask a q inv ks
      else excludedMask a q inv ks).testBit r = true at h
    by_cases hc : value (rowStart a (forbidden a q inv k)) k % q = 0
    · rw [if_pos hc] at h
      simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with he | ht
      · subst r
        exact ⟨Nat.mod_lt _ hq, k, by simp, hc⟩
      · obtain ⟨hr, k', hk', hd⟩ := ih ht
        exact ⟨hr, k', List.mem_cons_of_mem _ hk', hd⟩
    · rw [if_neg hc] at h
      obtain ⟨hr, k', hk', hd⟩ := ih h
      exact ⟨hr, k', List.mem_cons_of_mem _ hk', hd⟩

private theorem wheel_preserves_mod {q x y : ℕ} (k : ℕ) (h : x ≡ y [MOD q]) :
    value (wheel x) k ≡ value (wheel y) k [MOD q] :=
  ((Nat.ModEq.refl (n := q) 2147).add ((Nat.ModEq.refl (n := q) 4290).mul h)).add
    (Nat.ModEq.refl (n := q) (shift k))

private def eligibleRow (r : ℕ) : Bool :=
  [7, 17, 19].all (fun q => exponents.all (fun k => value (wheel r) k % q != 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem certified_rows :
    (List.range 2261).filter eligibleRow = rowResidues := by decide

private theorem eligible_residue (t : ℕ) (ht : IsStart 12 (wheel t)) :
    t % 2261 ∈ rowResidues := by
  rw [← certified_rows]
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  have hq' : 2 ≤ q ∧ q < 2147 ∧ q ∣ 2261 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  apply List.all_eq_true.mpr
  intro k hk
  apply bne_iff_ne.mpr
  have hmod : t % 2261 ≡ t [MOD q] := Nat.ModEq.of_dvd hq'.2.2 (Nat.mod_mod _ _)
  have hval := wheel_preserves_mod k hmod
  change value (wheel (t % 2261)) k % q = value (wheel t) k % q at hval
  rw [hval]
  exact prime_value_mod_ne_zero ht hq'.1 (by unfold wheel; omega) hk

private theorem row_mod_periodic (q r t k : ℕ) :
    value (rowStart r (t % q)) k % q = value (rowStart r t) k % q := by
  apply wheel_preserves_mod
  exact (Nat.ModEq.refl (n := q) r).add
    ((Nat.ModEq.refl (n := q) 2261).mul (Nat.mod_mod t q))

private theorem allowed_bit_outside {a q inv r : ℕ} (hq : 0 < q) (hr : q ≤ r) :
    (allowedMask a q inv).testBit r = false := by
  have hz : (excludedMask a q inv exponents).testBit r = false := by
    by_contra! h
    exact (not_lt_of_ge hr) (excluded_bit hq exponents (Bool.ne_false_iff.mp h)).1
  simp [allowedMask, Nat.one_shiftLeft, hz, not_lt_of_ge hr]

private theorem allowed_bit {a q inv t : ℕ} (hq : 2 ≤ q) (hq' : q < 2147)
    (ht : IsStart 12 (rowStart a t)) : (allowedMask a q inv).testBit (t % q) = true := by
  have hr := Nat.mod_lt t (by omega : 0 < q)
  have hz : (excludedMask a q inv exponents).testBit (t % q) = false := by
    by_contra! h
    obtain ⟨_, k, hk, hc⟩ := excluded_bit (by omega : 0 < q) exponents (Bool.ne_false_iff.mp h)
    rw [row_mod_periodic] at hc
    exact prime_value_mod_ne_zero ht hq (by unfold rowStart wheel; omega) hk hc
  simp [allowedMask, Nat.one_shiftLeft, hz, hr]

private theorem repeat_bit (width mask fuel i : ℕ)
    (hm : ∀ j, width ≤ j → mask.testBit j = false) :
    (repeatMask width mask fuel).testBit i =
      (decide (i < width * 2 ^ fuel) && mask.testBit (i % width)) := by
  induction fuel generalizing i with
  | zero =>
    simp only [repeatMask, pow_zero, Nat.mul_one]
    by_cases h : i < width
    · simp [h, Nat.mod_eq_of_lt h]
    · simp [h, hm i (by omega)]
  | succ fuel ih =>
    have hlen : width * 2 ^ (fuel + 1) = width * 2 ^ fuel * 2 := by
      rw [pow_succ, Nat.mul_assoc]
    rw [repeatMask, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.shiftLeft_eq, ih, ih, hlen]
    by_cases hi : i < width * 2 ^ fuel
    · have hlt : i < width * 2 ^ fuel * 2 := by omega
      have hn : ¬i ≥ width * 2 ^ fuel := by omega
      simp [hi, hlt, hn]
    · have hge : i ≥ width * 2 ^ fuel := by omega
      have hidx : (i - width * 2 ^ fuel) % width = i % width := by
        conv => rhs; rw [← Nat.sub_add_cancel hge]
        simp
      have hcut : (i - width * 2 ^ fuel < width * 2 ^ fuel) ↔
          i < width * 2 ^ fuel * 2 := by omega
      simp [hi, hge, hidx, hcut]

private theorem segment_bit {q inv fuel r i : ℕ} (hq : 2 ≤ q) (hq' : q < 2147)
    (hsize : blockWidth ≤ q * (1 <<< fuel)) (hi : i < blockWidth)
    (ht : IsStart 12 (rowStart r i)) :
    (segmentMask r (q, inv, fuel)).testBit i = true := by
  have hpos : 0 < q := by omega
  rw [Nat.one_shiftLeft] at hsize
  have hb : i < q * 2 ^ fuel := by omega
  simp only [segmentMask]
  rw [repeat_bit q _ _ _ (fun j hj => allowed_bit_outside hpos hj)]
  simpa [hb] using allowed_bit hq hq' ht

private theorem fold_survives (start i : ℕ) (data : List (ℕ × ℕ × ℕ)) (mask : ℕ)
    (hm : mask.testBit i = true) (hd : ∀ d ∈ data, (segmentMask start d).testBit i = true) :
    (data.foldl (fun mask d => mask &&& segmentMask start d) mask).testBit i = true := by
  induction data generalizing mask with
  | nil => exact hm
  | cons d ds ih =>
    apply ih
    · simp [hm, hd d (by simp)]
    · exact fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')

private theorem modulus_bounds :
    sieveModuli.all (fun (q, _, fuel) => decide
      (2 ≤ q ∧ q < 2147 ∧ blockWidth ≤ q * (1 <<< fuel))) = true := by decide

private theorem survivor_bit (start i : ℕ) (hi : i < blockWidth)
    (ht : IsStart 12 (rowStart start i)) : (survivors start sieveModuli).testBit i = true := by
  apply fold_survives
  · simp [Nat.one_shiftLeft, hi]
  · rintro ⟨q, inv, fuel⟩ hd
    have h := List.all_eq_true.mp modulus_bounds (q, inv, fuel) hd
    simp only [decide_eq_true_eq] at h
    exact segment_bit h.1 h.2.1 h.2.2 hi ht

private theorem listed_bit {i : ℕ} (cert : List (ℕ × ℕ))
    (h : (listedBits cert).testBit i = true) : ∃ k, (i, k) ∈ cert := by
  induction cert with
  | nil => simp [listedBits] at h
  | cons pair rest ih =>
    rcases pair with ⟨r, k⟩
    simp only [listedBits, Nat.testBit_or, Nat.one_shiftLeft,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with he | h
    · subst r
      exact ⟨k, by simp⟩
    · obtain ⟨k', h'⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ h'⟩

private def checkWitness (start : ℕ) (w : ℕ × ℕ) : Bool :=
  let k := w.2 % 16
  let q := w.2 / 16
  let m := value (rowStart start w.1) k
  decide (1 ≤ k ∧ k ≤ 13) &&
    (if q = 0 then
      decide (m - 1 < 1 <<< 48) && (powerMod m 2 48 (m - 1) != 1)
    else decide (2 ≤ q ∧ q < m ∧ m % q = 0))

private theorem witness_sound (start i code : ℕ)
    (ht : IsStart 12 (rowStart start i)) (hw : checkWitness start (i, code) = true) :
    False := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hk₁, hk₂⟩, hw⟩ := hw
  let m := value (rowStart start i) (code % 16)
  have hm : m.Prime := ht _ hk₁ hk₂
  by_cases hd : code / 16 = 0
  · simp only [if_pos hd, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Nat.one_shiftLeft] at hw
    have hm₂ : 2 < m := by unfold m value rowStart wheel; omega
    exact hw.2 (fermat_pass hm hm₂ hw.1)
  · simp only [if_neg hd, decide_eq_true_eq] at hw
    have he := (Nat.dvd_prime_two_le hm hw.1).1 (Nat.dvd_of_mod_eq_zero hw.2.2)
    exact (ne_of_lt hw.2.1) he

private def blockCertificate (b : ℕ) : List (ℕ × ℕ) := certificate[b]?.getD []

private def rowAt (b : ℕ) : ℕ := rowResidues[b]?.getD 0

private def ValidBlock (b : ℕ) : Prop :=
  survivors (rowAt b) sieveModuli = listedBits (blockCertificate b) ∧
  (blockCertificate b).all (checkWitness (rowAt b)) = true
private theorem no_start_in_block {b i : ℕ} (hblock : ValidBlock b) (hi : i < blockWidth)
    (ht : IsStart 12 (rowStart (rowAt b) i)) : False := by
  have h := survivor_bit (rowAt b) i hi ht
  rw [hblock.1] at h
  obtain ⟨code, hm⟩ := listed_bit _ h
  exact witness_sound _ _ _ ht (List.all_eq_true.mp hblock.2 (i, code) hm)

-- Check each residue row separately to bound the intermediate masks.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem block_ (b : ℕ) (hb : b < 216) : ValidBlock b := by
  interval_cases b <;> unfold ValidBlock <;> decide

private theorem checked_blocks (b : ℕ) (hb : b < 216) : ValidBlock b :=
  block_ b hb


-- The finite bound and the full board statement.

set_option maxRecDepth 4096 in
private theorem no_small_start {p : ℕ} (hp : p ≤ 10 ^ 12) (ht : IsStart 12 p) : False := by
  obtain ⟨t, rfl⟩ := start_on_wheel p ht
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (eligible_residue t ht)
  have he : rowResidues[j]? = some (t % 2261) :=
    List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩
  have hrow : rowAt j = t % 2261 := by simp [rowAt, he]
  have hlen : rowResidues.length = 216 := by decide
  have hj' : j < 216 := by omega
  have hu : t / 2261 < blockWidth := by
    change 2147 + 4290 * t ≤ 1000000000000 at hp
    change t / 2261 < 131072
    omega
  apply no_start_in_block (checked_blocks j hj') hu
  rwa [rowStart, hrow, Nat.mod_add_div]

private theorem a12_bound : a 12 > 10 ^ 12 := by
  by_contra! h
  have hex : {p : ℕ | IsStart 12 p}.Nonempty := ⟨29503289812427, upper_witness⟩
  exact no_small_start h (Nat.sInf_mem hex)

end OMA.S_oeis_a165235

open OMA.S_oeis_a165235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165235.main := by
  exact ⟨fun _ _ p _ k hk _ => successive_gap p k hk,
    fun n _ => shifts_admissible n,
    fun h n _ => conditional_infinitude h n, first_twin, first_triple, a12_bound⟩
