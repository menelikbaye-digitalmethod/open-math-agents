import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1

/-!
Full proof of `H1` for `Erdos1052...R1.H4.R1.H1.R1.H1.R1.H1`:
constructs 14 pairwise coprime divisors `≡ 2 (mod 3)` of `2 ^ (4096 * m) + 1` coprime to
`2 ^ 4096 + 1` for each `m ∈ {2975, 5 ^ 16, 19 ^ 39}` by splitting 7 distinct cyclotomic
factors `((cyclotomic d ℤ).eval (-(2 ^ 4096 : ℤ))).natAbs` into `p_d` and `cycVal d / p_d`.
-/

open Polynomial Finset
open scoped BigOperators

namespace F14Proof

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private def modPow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 m
  | f + 1, b, e =>
    let r := modPow m f (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
    cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul r b) m) r

private lemma modPow_eq (m f b e : ℕ) (he : e < 2 ^ f) : modPow m f b e = b ^ e % m := by
  induction f generalizing b e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPow, nat_mod_eq]
  | succ f ih =>
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have hrec0 := ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2) he2
    simp only [nat_mod_eq, nat_mul_eq, nat_div_eq] at hrec0
    have hrec : modPow m f (b * b % m) (e / 2) = b ^ (2 * (e / 2)) % m := by
      rw [hrec0, ← Nat.pow_mod, ← sq, ← pow_mul]
    simp only [modPow, nat_mod_eq, nat_mul_eq, nat_div_eq]
    have hrem : e % 2 = 0 ∨ e % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · have hb0 : Nat.beq (e % 2) 1 = false := by rw [h0]; rfl
      rw [hb0, cond_false, hrec]
      congr 2
      omega
    · have hb1 : Nat.beq (e % 2) 1 = true := by rw [h1]; rfl
      rw [hb1, cond_true, hrec, Nat.mod_mul_mod, ← pow_succ]
      congr 2
      omega

private lemma coprime_of_mod {x B : ℕ} (h : Nat.gcd x (B % x) = 1) : x.Coprime B := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.gcd_comm]
  exact h

private lemma coprime_div_of_mod {x B : ℕ} (hx : 0 < x) (hd : x ∣ B)
    (h : Nat.gcd x ((B % (x * x)) / x) = 1) : x.Coprime (B / x) := by
  obtain ⟨y, hy⟩ := hd
  rw [hy, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hx] at h
  rw [hy, Nat.mul_div_cancel_left _ hx]
  exact coprime_of_mod h

private noncomputable def cycVal (d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic d ℤ).eval (-(2 ^ 4096 : ℤ))).natAbs

private lemma natAbs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ d ∈ S, f d).natAbs = ∏ d ∈ S, (f d).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma cycVal_one : cycVal 1 = 2 ^ 4096 + 1 := by
  unfold cycVal
  simp only [cyclotomic_one, eval_sub, eval_X, eval_one]
  have h : -(2 ^ 4096 : ℤ) - 1 = -((2 ^ 4096 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma prod_cycVal_divisors {d : ℕ} (hd : 0 < d) (hodd : Odd d) :
    (∏ i ∈ d.divisors, cycVal i) = 2 ^ (4096 * d) + 1 := by
  have val := congrArg (Polynomial.eval (-(2 ^ 4096 : ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, hodd.neg_pow] at val
  unfold cycVal
  rw [← natAbs_prod, val]
  have h : -((2 ^ 4096 : ℤ) ^ d) - 1 = -((2 ^ (4096 * d) + 1 : ℕ) : ℤ) := by
    push_cast
    rw [pow_mul]
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma cycVal_dvd_pow {d m : ℕ} (hm : 0 < m) (hodd : Odd m) (hdm : d ∣ m) :
    cycVal d ∣ 2 ^ (4096 * m) + 1 := by
  rw [← prod_cycVal_divisors hm hodd]
  exact Finset.dvd_prod_of_mem cycVal (Nat.mem_divisors.mpr ⟨hdm, hm.ne'⟩)

private lemma two_pow_4096_mul_add_one_mod3 (d : ℕ) : (2 ^ (4096 * d) + 1) % 3 = 2 := by
  have h4 : 2 ^ (4096 * d) = 4 ^ (2048 * d) := by
    rw [show 4096 * d = 2 * (2048 * d) by omega, pow_mul]
    norm_num
  rw [h4]
  have hm : 4 ^ (2048 * d) + 1 ≡ 2 [MOD 3] := by
    simpa [one_pow] using ((show 4 ≡ 1 [MOD 3] by decide).pow (2048 * d)).add_right 1
  exact hm

private lemma prod_mod3_eq_one {S : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x % 3 = 1) :
    (∏ x ∈ S, f x) % 3 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod,
        hf a (Finset.mem_insert_self a T),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma cycVal_mod3 {d : ℕ} (h1 : 1 < d) (hodd : Odd d) : cycVal d % 3 = 1 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd0 : 0 < d := by omega
    have hprod := prod_cycVal_divisors hd0 hodd
    have hmem_d : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hd0.ne'⟩
    have hmem_1 : 1 ∈ d.divisors.erase d :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨one_dvd d, hd0.ne'⟩⟩
    rw [← Finset.mul_prod_erase d.divisors cycVal hmem_d,
        ← Finset.mul_prod_erase (d.divisors.erase d) cycVal hmem_1,
        cycVal_one] at hprod
    let R := (d.divisors.erase d).erase 1
    have hR1 : (∏ i ∈ R, cycVal i) % 3 = 1 := by
      apply prod_mod3_eq_one
      intro i hi
      have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
      have hid_ne : i ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
      have hid : i ∣ d := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
      have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hid hd0
      have hi_lt : i < d := lt_of_le_of_ne (Nat.le_of_dvd hd0 hid) hid_ne
      exact ih i hi_lt (by omega) (hodd.of_dvd_nat hid)
    have hmod := congrArg (· % 3) hprod
    rw [two_pow_4096_mul_add_one_mod3 d] at hmod
    have hc1 : (2 ^ 4096 + 1) % 3 = 2 := by simpa using two_pow_4096_mul_add_one_mod3 1
    change (cycVal d * ((2 ^ 4096 + 1) * ∏ i ∈ R, cycVal i)) % 3 = 2 at hmod
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ 4096 + 1), hc1, hR1] at hmod
    have hlt3 : cycVal d % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

private lemma cycVal_coprime {m d₁ d₂ : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hcop : m.Coprime (2 ^ (4096 * m) + 1))
    (hd1 : d₁ ∣ m) (hd2 : d₂ ∣ m) (hne : d₁ ≠ d₂) :
    (cycVal d₁).Coprime (cycVal d₂) := by
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  have : Fact p.Prime := ⟨hp⟩
  have hpm_dvd : p ∣ 2 ^ (4096 * m) + 1 := hp1.trans (cycVal_dvd_pow hm hodd hd1)
  have hp_not_m : ¬ p ∣ m := fun hpm =>
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpm_dvd)
  have hnz1 : NeZero (d₁ : ZMod p) :=
    ⟨fun hz => hp_not_m (((ZMod.natCast_eq_zero_iff d₁ p).mp hz).trans hd1)⟩
  have hnz2 : NeZero (d₂ : ZMod p) :=
    ⟨fun hz => hp_not_m (((ZMod.natCast_eq_zero_iff d₂ p).mp hz).trans hd2)⟩
  have is_root {d : ℕ} (hpd : p ∣ cycVal d) :
      (Polynomial.cyclotomic d (ZMod p)).IsRoot (-(2 ^ 4096 : ZMod p)) := by
    have hzd : (p : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (-(2 ^ 4096 : ℤ)) :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd)
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int d (ZMod p)]
    have hx : (-(2 ^ 4096 : ZMod p)) = (Int.castRingHom (ZMod p)) (-(2 ^ 4096 : ℤ)) := by simp
    rw [hx, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hzd
  have hprim1 := (Polynomial.isRoot_cyclotomic_iff (n := d₁) (R := ZMod p)).mp (is_root hp1)
  have hprim2 := (Polynomial.isRoot_cyclotomic_iff (n := d₂) (R := ZMod p)).mp (is_root hp2)
  exact hne (hprim1.eq_orderOf.trans hprim2.eq_orderOf.symm)

private def rowOk (f d p : ℕ) (es : List ℕ) : Bool :=
  Nat.ble 2 p &&
    Nat.beq (Nat.mod p 3) 2 &&
    Nat.ble (Nat.add (4096 * d) 1) (2 ^ f) &&
    Nat.beq (Nat.mod (Nat.add (modPow p f 2 (4096 * d)) 1) p) 0 &&
    Nat.beq (Nat.gcd p (Nat.div (Nat.mod (Nat.add (modPow (Nat.mul p p) f 2 (4096 * d)) 1) (Nat.mul p p)) p)) 1 &&
    es.all (fun e =>
      Nat.ble (Nat.add (4096 * e) 1) (2 ^ f) &&
        Nat.beq (Nat.gcd p (Nat.mod (Nat.add (modPow p f 2 (4096 * e)) 1) p)) 1)

private def splitPair (d p : ℕ) : Prop :=
  let y := cycVal d / p
  p % 3 = 2 ∧ y % 3 = 2 ∧ p ∣ cycVal d ∧ y ∣ cycVal d ∧ p.Coprime y

private lemma splitPair_of_rowOk {f d p : ℕ} {es : List ℕ}
    (hd1 : 1 < d) (hodd : Odd d) (hok : rowOk f d p es = true)
    (hcov : ∀ i ∈ d.divisors.erase d, ∃ e ∈ es, i ∣ e ∧ e ∣ d) :
    splitPair d p := by
  classical
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq,
    nat_mod_eq, nat_add_eq, nat_mul_eq, nat_div_eq] at hok
  obtain ⟨⟨⟨⟨⟨hp2, hp3⟩, hdf⟩, hpdvdB⟩, hpsq⟩, hes⟩ := hok
  have hd0 : 0 < d := by omega
  have hp0 : 0 < p := by omega
  rw [modPow_eq p f 2 (4096 * d) hdf, Nat.mod_add_mod] at hpdvdB
  rw [modPow_eq (p * p) f 2 (4096 * d) hdf, Nat.mod_add_mod] at hpsq
  have hp_pow : p ∣ 2 ^ (4096 * d) + 1 := Nat.dvd_of_mod_eq_zero hpdvdB
  have hp_cop_proper : ∀ i ∈ d.divisors.erase d, p.Coprime (cycVal i) := by
    intro i hi
    obtain ⟨e, he_mem, hie, hed⟩ := hcov i hi
    obtain ⟨hef, hegcd⟩ := hes e he_mem
    rw [modPow_eq p f 2 (4096 * e) hef, Nat.mod_add_mod] at hegcd
    have hp_cop_e : p.Coprime (2 ^ (4096 * e) + 1) := coprime_of_mod hegcd
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos hed hd0
    have he_odd : Odd e := hodd.of_dvd_nat hed
    exact hp_cop_e.coprime_dvd_right (cycVal_dvd_pow he0 he_odd hie)
  have hp_cop_prod : p.Coprime (∏ i ∈ d.divisors.erase d, cycVal i) :=
    Nat.Coprime.prod_right hp_cop_proper
  have hprod := prod_cycVal_divisors hd0 hodd
  have hmem_d : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hd0.ne'⟩
  rw [← Finset.mul_prod_erase d.divisors cycVal hmem_d, mul_comm] at hprod
  have hp_cyc : p ∣ cycVal d := hp_cop_prod.dvd_of_dvd_mul_left (hprod.symm ▸ hp_pow)
  let y := cycVal d / p
  have hpy : p * y = cycVal d := Nat.mul_div_cancel' hp_cyc
  have hy_cyc : y ∣ cycVal d := ⟨p, by rw [← hpy, mul_comm]⟩
  have hcyc_mod3 : cycVal d % 3 = 1 := cycVal_mod3 hd1 hodd
  have hy3 : y % 3 = 2 := by
    have hm := congrArg (· % 3) hpy
    rw [hcyc_mod3, Nat.mul_mod, hp3] at hm
    have hylt : y % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hp_cop_div : p.Coprime ((2 ^ (4096 * d) + 1) / p) := coprime_div_of_mod hp0 hp_pow hpsq
  have hy_dvd_div : y ∣ (2 ^ (4096 * d) + 1) / p := by
    apply Nat.dvd_div_of_mul_dvd
    rw [hpy]
    exact cycVal_dvd_pow hd0 hodd dvd_rfl
  exact ⟨hp3, hy3, hp_cyc, hy_cyc, hp_cop_div.coprime_dvd_right hy_dvd_div⟩

private lemma splitPair_of_prime_pow {f q k p : ℕ}
    (hq : q.Prime) (hqodd : Odd q) (hk : 1 ≤ k)
    (hok : rowOk f (q ^ k) p [q ^ (k - 1)] = true) :
    splitPair (q ^ k) p := by
  have hd1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega)
  have hodd : Odd (q ^ k) := hqodd.pow
  refine splitPair_of_rowOk hd1 hodd hok ?_
  intro i hi
  have hne : i ≠ q ^ k := (Finset.mem_erase.mp hi).1
  have hdvd : i ∣ q ^ k := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1
  obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have hjlt : j ≤ k - 1 := by
    by_contra hc
    exact hne (by congr 1; omega)
  exact ⟨q ^ (k - 1), List.mem_singleton.mpr rfl, Nat.pow_dvd_pow q hjlt,
    Nat.pow_dvd_pow q (by omega)⟩

private lemma build_fourteen {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hcop : m.Coprime (2 ^ (4096 * m) + 1))
    (d p : Fin 7 → ℕ)
    (hd_gt : ∀ r, 1 < d r)
    (hd_dvd : ∀ r, d r ∣ m)
    (hd_inj : ∀ r₁ r₂, r₁ ≠ r₂ → d r₁ ≠ d r₂)
    (hsplit : ∀ r, splitPair (d r) (p r)) :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * m) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  let idx (i : Fin 14) : Fin 7 := ⟨i.val / 2, by omega⟩
  let F (i : Fin 14) : ℕ :=
    if i.val % 2 = 0 then p (idx i) else cycVal (d (idx i)) / p (idx i)
  have hF_dvd_cyc (i : Fin 14) : F i ∣ cycVal (d (idx i)) := by
    dsimp [F]
    split_ifs
    · exact (hsplit (idx i)).2.2.1
    · exact (hsplit (idx i)).2.2.2.1
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · dsimp [F]
      split_ifs
      · exact (hsplit (idx i)).1
      · exact (hsplit (idx i)).2.1
    · exact (hF_dvd_cyc i).trans (cycVal_dvd_pow hm hodd (hd_dvd (idx i)))
    · rw [← cycVal_one]
      have hne1 : d (idx i) ≠ 1 := ne_of_gt (hd_gt (idx i))
      exact (cycVal_coprime hm hodd hcop (hd_dvd (idx i)) (one_dvd m) hne1).coprime_dvd_left
        (hF_dvd_cyc i)
  · intro i j hij
    by_cases hsame : idx i = idx j
    · have hpar : i.val % 2 ≠ j.val % 2 := by
        intro hp_eq
        apply hij
        ext
        have hdiv_eq : i.val / 2 = j.val / 2 := congrArg Fin.val hsame
        omega
      dsimp [F]
      rw [hsame]
      have hi2 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
      have hj2 : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
      rcases hi2 with hi0 | hi1 <;> rcases hj2 with hj0 | hj1
      · omega
      · simp only [hi0, hj1, ↓reduceIte, one_ne_zero]
        exact (hsplit (idx j)).2.2.2.2
      · simp only [hi1, hj0, ↓reduceIte, one_ne_zero]
        exact (hsplit (idx j)).2.2.2.2.symm
      · omega
    · exact ((cycVal_coprime hm hodd hcop (hd_dvd (idx i)) (hd_dvd (idx j))
        (hd_inj (idx i) (idx j) hsame)).coprime_dvd_left (hF_dvd_cyc i)).coprime_dvd_right
        (hF_dvd_cyc j)

private lemma coprime_of_modPow_cert {r m f : ℕ}
    (hf : Nat.ble (Nat.add (4096 * m) 1) (2 ^ f) = true)
    (hc : Nat.beq (Nat.gcd r (Nat.mod (Nat.add (modPow r f 2 (4096 * m)) 1) r)) 1 = true) :
    r.Coprime (2 ^ (4096 * m) + 1) := by
  have hf' : 4096 * m < 2 ^ f := by
    simpa [nat_add_eq] using Nat.ble_eq.mp hf
  have h := Nat.beq_eq.mp hc
  simp only [nat_mod_eq, nat_add_eq] at h
  rw [modPow_eq r f 2 (4096 * m) hf', Nat.mod_add_mod] at h
  exact coprime_of_mod h

private theorem cop_cert_2975 :
    Nat.beq (Nat.gcd 2975 (Nat.mod (Nat.add (modPow 2975 25 2 (4096 * 2975)) 1) 2975)) 1 = true := by
  decide +kernel

private lemma coprime_2975 : (2975 : ℕ).Coprime (2 ^ (4096 * 2975) + 1) :=
  coprime_of_modPow_cert (f := 25) (by decide +kernel) cop_cert_2975

private theorem cop_cert_5_16 :
    Nat.beq (Nat.gcd 5 (Nat.mod (Nat.add (modPow 5 55 2 (4096 * 5 ^ 16)) 1) 5)) 1 = true := by
  decide +kernel

private lemma coprime_5_16 : (5 ^ 16 : ℕ).Coprime (2 ^ (4096 * 5 ^ 16) + 1) :=
  (coprime_of_modPow_cert (r := 5) (m := 5 ^ 16) (f := 55) (by decide +kernel) cop_cert_5_16).pow_left 16

private theorem hf_19_39 :
    Nat.ble (Nat.add (4096 * 19 ^ 39) 1) (2 ^ 185) = true := by decide +kernel

private theorem cop_cert_19_39 :
    Nat.beq (Nat.gcd 19 (Nat.mod (Nat.add (modPow 19 185 2 (4096 * 19 ^ 39)) 1) 19)) 1 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private lemma coprime_19_39 : (19 ^ 39 : ℕ).Coprime (2 ^ (4096 * 19 ^ 39) + 1) :=
  Nat.Coprime.pow_left 39 (coprime_of_modPow_cert hf_19_39 cop_cert_19_39)

private theorem cert_2975_0 :
    rowOk 15 5 14172161 [1] = true := by decide +kernel

private theorem cov_2975_0 :
    (∀ i ∈ (5 : ℕ).divisors.erase 5, i ∈ ([1] : List ℕ)) := by decide +kernel

private lemma split_2975_0 : splitPair 5 14172161 := by
  refine splitPair_of_rowOk (by decide) ⟨2, rfl⟩ cert_2975_0 ?_
  intro i hi
  exact ⟨i, cov_2975_0 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_1 :
    rowOk 15 7 6307841 [1] = true := by decide +kernel

private theorem cov_2975_1 :
    (∀ i ∈ (7 : ℕ).divisors.erase 7, i ∈ ([1] : List ℕ)) := by decide +kernel

private lemma split_2975_1 : splitPair 7 6307841 := by
  refine splitPair_of_rowOk (by decide) ⟨3, rfl⟩ cert_2975_1 ?_
  intro i hi
  exact ⟨i, cov_2975_1 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_2 :
    rowOk 17 17 159318017 [1] = true := by decide +kernel

private theorem cov_2975_2 :
    (∀ i ∈ (17 : ℕ).divisors.erase 17, i ∈ ([1] : List ℕ)) := by decide +kernel

private lemma split_2975_2 : splitPair 17 159318017 := by
  refine splitPair_of_rowOk (by decide) ⟨8, rfl⟩ cert_2975_2 ?_
  intro i hi
  exact ⟨i, cov_2975_2 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_3 :
    rowOk 18 35 1146881 [1, 5, 7] = true := by decide +kernel

private theorem cov_2975_3 :
    (∀ i ∈ (35 : ℕ).divisors.erase 35, i ∈ ([1, 5, 7] : List ℕ)) := by decide +kernel

private lemma split_2975_3 : splitPair 35 1146881 := by
  refine splitPair_of_rowOk (by decide) ⟨17, rfl⟩ cert_2975_3 ?_
  intro i hi
  exact ⟨i, cov_2975_3 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_4 :
    rowOk 19 119 21446657 [1, 7, 17] = true := by decide +kernel

private theorem cov_2975_4 :
    (∀ i ∈ (119 : ℕ).divisors.erase 119, i ∈ ([1, 7, 17] : List ℕ)) := by decide +kernel

private lemma split_2975_4 : splitPair 119 21446657 := by
  refine splitPair_of_rowOk (by decide) ⟨59, rfl⟩ cert_2975_4 ?_
  intro i hi
  exact ⟨i, cov_2975_4 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_5 :
    rowOk 21 425 12819251201 [1, 5, 17, 25, 85] = true := by decide +kernel

private theorem cov_2975_5 :
    (∀ i ∈ (425 : ℕ).divisors.erase 425, i ∈ ([1, 5, 17, 25, 85] : List ℕ)) := by decide +kernel

private lemma split_2975_5 : splitPair 425 12819251201 := by
  refine splitPair_of_rowOk (by decide) ⟨212, rfl⟩ cert_2975_5 ?_
  intro i hi
  exact ⟨i, cov_2975_5 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_2975_6 :
    rowOk 22 595 536166401 [1, 5, 7, 17, 35, 85, 119] = true := by decide +kernel

private theorem cov_2975_6 :
    (∀ i ∈ (595 : ℕ).divisors.erase 595, i ∈ ([1, 5, 7, 17, 35, 85, 119] : List ℕ)) := by decide +kernel

private lemma split_2975_6 : splitPair 595 536166401 := by
  refine splitPair_of_rowOk (by decide) ⟨297, rfl⟩ cert_2975_6 ?_
  intro i hi
  exact ⟨i, cov_2975_6 i hi, dvd_rfl, (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1⟩

private theorem cert_5_0 :
    rowOk 15 (5 ^ 1) 14172161 [5 ^ 0] = true := by decide +kernel

private lemma split_5_0 : splitPair (5 ^ 1) 14172161 :=
  splitPair_of_prime_pow (q := 5) (k := 1) (by decide) (by decide) (by decide) cert_5_0

private theorem cert_5_1 :
    rowOk 19 (5 ^ 3) 16384001 [5 ^ 2] = true := by decide +kernel

private lemma split_5_1 : splitPair (5 ^ 3) 16384001 :=
  splitPair_of_prime_pow (q := 5) (k := 3) (by decide) (by decide) (by decide) cert_5_1

private theorem cert_5_2 :
    rowOk 24 (5 ^ 5) 100249600001 [5 ^ 4] = true := by decide +kernel

private lemma split_5_2 : splitPair (5 ^ 5) 100249600001 :=
  splitPair_of_prime_pow (q := 5) (k := 5) (by decide) (by decide) (by decide) cert_5_2

private theorem cert_5_3 :
    rowOk 26 (5 ^ 6) 4754176000001 [5 ^ 5] = true := by decide +kernel

private lemma split_5_3 : splitPair (5 ^ 6) 4754176000001 :=
  splitPair_of_prime_pow (q := 5) (k := 6) (by decide) (by decide) (by decide) cert_5_3

private theorem cert_5_4 :
    rowOk 29 (5 ^ 7) 409600000001 [5 ^ 6] = true := by decide +kernel

private lemma split_5_4 : splitPair (5 ^ 7) 409600000001 :=
  splitPair_of_prime_pow (q := 5) (k := 7) (by decide) (by decide) (by decide) cert_5_4

private theorem cert_5_5 :
    rowOk 33 (5 ^ 9) 1504000000001 [5 ^ 8] = true := by decide +kernel

private lemma split_5_5 : splitPair (5 ^ 9) 1504000000001 :=
  splitPair_of_prime_pow (q := 5) (k := 9) (by decide) (by decide) (by decide) cert_5_5

private theorem cert_5_6 :
    rowOk 50 (5 ^ 16) 2882500000000000001 [5 ^ 15] = true := by decide +kernel

private lemma split_5_6 : splitPair (5 ^ 16) 2882500000000000001 :=
  splitPair_of_prime_pow (q := 5) (k := 16) (by decide) (by decide) (by decide) cert_5_6

private theorem cert_19_0 :
    rowOk 17 (19 ^ 1) 194560001 [19 ^ 0] = true := by decide +kernel

private lemma split_19_0 : splitPair (19 ^ 1) 194560001 :=
  splitPair_of_prime_pow (q := 19) (k := 1) (by decide) (by decide) (by decide) cert_19_0

private theorem cert_19_1 :
    rowOk 21 (19 ^ 2) 964083713 [19 ^ 1] = true := by decide +kernel

private lemma split_19_1 : splitPair (19 ^ 2) 964083713 :=
  splitPair_of_prime_pow (q := 19) (k := 2) (by decide) (by decide) (by decide) cert_19_1

private theorem cert_19_2 :
    rowOk 51 (19 ^ 9) 1401032538708951041 [19 ^ 8] = true := by decide +kernel

private lemma split_19_2 : splitPair (19 ^ 9) 1401032538708951041 :=
  splitPair_of_prime_pow (q := 19) (k := 9) (by decide) (by decide) (by decide) cert_19_2

private theorem cert_19_3 :
    rowOk 59 (19 ^ 11) 940928166081691107329 [19 ^ 10] = true := by decide +kernel

private lemma split_19_3 : splitPair (19 ^ 11) 940928166081691107329 :=
  splitPair_of_prime_pow (q := 19) (k := 11) (by decide) (by decide) (by decide) cert_19_3

private theorem cert_19_4 :
    rowOk 97 (19 ^ 20) 17244475503596123413118268669953 [19 ^ 19] = true := by decide +kernel

private lemma split_19_4 : splitPair (19 ^ 20) 17244475503596123413118268669953 :=
  splitPair_of_prime_pow (q := 19) (k := 20) (by decide) (by decide) (by decide) cert_19_4

private theorem cert_19_5 :
    rowOk 102 (19 ^ 21) 1078747873099459609962942574670184449 [19 ^ 20] = true := by decide +kernel

private lemma split_19_5 : splitPair (19 ^ 21) 1078747873099459609962942574670184449 :=
  splitPair_of_prime_pow (q := 19) (k := 21) (by decide) (by decide) (by decide) cert_19_5

private theorem cert_19_6 :
    rowOk 148 (19 ^ 32) 312564193192533974620350957825568964736493114163201 [19 ^ 31] = true := by decide +kernel

private lemma split_19_6 : splitPair (19 ^ 32) 312564193192533974620350957825568964736493114163201 :=
  splitPair_of_prime_pow (q := 19) (k := 32) (by decide) (by decide) (by decide) cert_19_6

private def d2975 : Fin 7 → ℕ := ![5, 7, 17, 35, 119, 425, 595]
private def p2975 : Fin 7 → ℕ := ![14172161, 6307841, 159318017, 1146881, 21446657, 12819251201, 536166401]

private def d5 : Fin 7 → ℕ := ![5 ^ 1, 5 ^ 3, 5 ^ 5, 5 ^ 6, 5 ^ 7, 5 ^ 9, 5 ^ 16]
private def p5 : Fin 7 → ℕ := ![14172161, 16384001, 100249600001, 4754176000001, 409600000001, 1504000000001, 2882500000000000001]

private def d19 : Fin 7 → ℕ := ![19 ^ 1, 19 ^ 2, 19 ^ 9, 19 ^ 11, 19 ^ 20, 19 ^ 21, 19 ^ 32]
private def p19 : Fin 7 → ℕ := ![194560001, 964083713, 1401032538708951041, 940928166081691107329, 17244475503596123413118268669953, 1078747873099459609962942574670184449, 312564193192533974620350957825568964736493114163201]

private lemma case_2975 :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * 2975) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  refine build_fourteen (by decide) (by decide) coprime_2975 d2975 p2975
    (by decide) (by decide) (by decide) ?_
  intro r
  fin_cases r
  · exact split_2975_0
  · exact split_2975_1
  · exact split_2975_2
  · exact split_2975_3
  · exact split_2975_4
  · exact split_2975_5
  · exact split_2975_6

private lemma case_5_16 :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * 5 ^ 16) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  have hd_gt : ∀ r : Fin 7, 1 < d5 r := by
    intro r; fin_cases r <;> decide
  have hd_dvd : ∀ r : Fin 7, d5 r ∣ 5 ^ 16 := by
    intro r
    fin_cases r <;> exact Nat.pow_dvd_pow 5 (by decide)
  have hd_inj : ∀ r₁ r₂ : Fin 7, r₁ ≠ r₂ → d5 r₁ ≠ d5 r₂ := by
    decide
  refine build_fourteen (by positivity) ((show Odd 5 by decide).pow) coprime_5_16 d5 p5
    hd_gt hd_dvd hd_inj ?_
  intro r
  fin_cases r
  · exact split_5_0
  · exact split_5_1
  · exact split_5_2
  · exact split_5_3
  · exact split_5_4
  · exact split_5_5
  · exact split_5_6

private lemma case_19_39 :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * 19 ^ 39) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  have hd_gt : ∀ r : Fin 7, 1 < d19 r := by
    intro r; fin_cases r <;> decide
  have hd_dvd : ∀ r : Fin 7, d19 r ∣ 19 ^ 39 := by
    intro r
    fin_cases r <;> exact Nat.pow_dvd_pow 19 (by decide)
  have hd_inj : ∀ r₁ r₂ : Fin 7, r₁ ≠ r₂ → d19 r₁ ≠ d19 r₂ := by
    decide
  refine build_fourteen (by positivity) ((show Odd 19 by decide).pow) coprime_19_39 d19 p19
    hd_gt hd_dvd hd_inj ?_
  intro r
  fin_cases r
  · exact split_19_0
  · exact split_19_1
  · exact split_19_2
  · exact split_19_3
  · exact split_19_4
  · exact split_19_5
  · exact split_19_6

end F14Proof

open F14Proof in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact case_2975
  · exact case_5_16
  · exact case_19_39
