import OMAStatements.S_oeis_a080289

-- Credit: @Carson1903

namespace ShortA080289
open Finset

private abbrev Rep (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ ¬a.Prime ∧ 1 < b ∧ ¬b.Prime ∧ a.Coprime b ∧ a + b = n

private lemma two_missing {n m : ℕ} (hn : n ≠ 0)
    (hc : n.primeFactors.card + 2 ≤ (Nat.primesLE m).card) :
    ∃ p ∈ Nat.primesLE m, ∃ q ∈ Nat.primesLE m, p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n := by
  have h1 := Finset.le_card_sdiff n.primeFactors (Nat.primesLE m)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nat.primesLE m \ n.primeFactors).card)
  obtain ⟨hpm, hpn⟩ := mem_sdiff.mp hp; obtain ⟨hqm, hqn⟩ := mem_sdiff.mp hq
  exact ⟨p, hpm, q, hqm, hpq,
    fun h => hpn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpm).2, h, hn⟩),
    fun h => hqn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hqm).2, h, hn⟩)⟩

private lemma dyadic_card (m : ℕ) : m ≤ (2 ^ m).primesLE.card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
    have hstep : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hsub : insert p (2 ^ m).primesLE ⊆ (2 ^ (m + 1)).primesLE := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact Nat.mem_primesLE.mpr ⟨hstep ▸ hle, hp⟩
      · have := Nat.mem_primesLE.mp hx; exact Nat.mem_primesLE.mpr ⟨by omega, this.2⟩
    have hnot : p ∉ (2 ^ m).primesLE := fun h => by have := Nat.le_of_mem_primesLE h; omega
    have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega

private lemma small_card (n k : ℕ) :
    (n.primeFactors.filter (· ≤ k + 1)).card ≤ (k + 1) / 2 + 1 := by
  simpa using card_le_card_of_injOn (fun x => if x = 2 then 0 else x / 2)
    (fun x hx => mem_range.mpr <| by have := (mem_filter.mp hx).2; dsimp only; split <;> omega)
    (fun x hx y hy h => by
      have hx' := Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1
      have hy' := Nat.prime_of_mem_primeFactors (mem_filter.mp hy).1
      have px := hx'.eq_two_or_odd; have py := hy'.eq_two_or_odd
      have hx2 := hx'.two_le; have hy2 := hy'.two_le
      by_cases hx0 : x = 2 <;> by_cases hy0 : y = 2 <;> simp [hx0, hy0] at h <;> omega)

private def cap (k : ℕ) : ℕ := if k ≤ 8 then 29 else if k ≤ 15 then 59 else 317

set_option maxRecDepth 4000 in
private lemma num_mid : ∀ i : Fin 64, 8 ≤ i.val →
    i.val + 2 ≤ (Nat.primesLE (cap i.val)).card ∧
    (i.val + 3) * (cap i.val) ^ 2 ≤ (i.val + 2) ^ (i.val - (Nat.primesLE (i.val + 1)).card) := by
  decide +kernel

private lemma find_primes {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n ∧
      (n.primeFactors.card + 3) * (∏ r ∈ n.primeFactors.filter (· ≤ n.primeFactors.card + 1), r) *
        p * q ≤ n := by
  let k := n.primeFactors.card
  let S := n.primeFactors.filter (· ≤ k + 1)
  let L := n.primeFactors.filter (fun r => ¬r ≤ k + 1)
  have hn0 : n ≠ 0 := by omega
  have hprod : (∏ r ∈ S, r) * (∏ r ∈ L, r) ≤ n := by
    rw [prod_filter_mul_prod_filter_not]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have htot : S.card + L.card = k := card_filter_add_card_filter_not _
  by_cases hk8 : k < 8
  · obtain ⟨p, hp, q, hq, hd, hpn, hqn⟩ := two_missing hn0 (m := 23) (by
      have h23c : (Nat.primesLE 23).card = 9 := by decide
      change k + 2 ≤ _
      omega)
    have h23 : p * q ≤ 437 := (by decide : ∀ x ∈ Nat.primesLE 23, ∀ y ∈ Nat.primesLE 23, x ≠ y → x * y ≤ 437) p hp q hq hd
    have hS : (∏ r ∈ S, r) ≤ 210 := by
      have hsub : S ⊆ Nat.primesLE 8 := fun r hr =>
        Nat.mem_primesLE.mpr ⟨by have := (mem_filter.mp hr).2; omega, Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1⟩
      exact (prod_le_prod_of_subset_of_one_le' hsub fun x hx _ => (Nat.mem_primesLE.mp hx).2.one_le).trans (by decide)
    refine ⟨p, q, (Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hq).2, hd, hpn, hqn, ?_⟩
    change (k + 3) * (∏ r ∈ S, r) * p * q ≤ n
    have : (k + 3) * (∏ r ∈ S, r) * (p * q) ≤ 10 * 210 * 437 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hS) h23
    linarith [show (k + 3) * (∏ r ∈ S, r) * p * q = (k + 3) * (∏ r ∈ S, r) * (p * q) by ring]
  · by_cases hk64 : k < 64
    · obtain ⟨hcard, hsc⟩ := num_mid ⟨k, hk64⟩ (by simpa using Nat.le_of_not_gt hk8)
      obtain ⟨p, hp, q, hq, hd, hpn, hqn⟩ := two_missing hn0 hcard
      have hs : S ⊆ Nat.primesLE (k + 1) := fun r hr =>
        Nat.mem_primesLE.mpr ⟨(mem_filter.mp hr).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1⟩
      have hL : k - (Nat.primesLE (k + 1)).card ≤ L.card := by have := card_le_card hs; omega
      have hbig : (k + 2) ^ L.card ≤ ∏ r ∈ L, r :=
        pow_card_le_prod L id (k + 2) fun x hx => by have := (mem_filter.mp hx).2; dsimp; omega
      have hpq : p * q ≤ (cap k) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.le_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hq)
      refine ⟨p, q, (Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hq).2, hd, hpn, hqn, ?_⟩
      calc (k + 3) * (∏ r ∈ S, r) * p * q
          = (∏ r ∈ S, r) * ((k + 3) * (p * q)) := by ring
        _ ≤ (∏ r ∈ S, r) * ((k + 3) * (cap k) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpq)
        _ ≤ (∏ r ∈ S, r) * (k + 2) ^ L.card :=
            Nat.mul_le_mul_left _ (hsc.trans (Nat.pow_le_pow_right (by omega) hL))
        _ ≤ (∏ r ∈ S, r) * (∏ r ∈ L, r) := Nat.mul_le_mul_left _ hbig
        _ ≤ n := hprod
    · obtain ⟨p, hp, q, hq, hd, hpn, hqn⟩ := two_missing hn0 (dyadic_card (k + 2))
      have hsc : S.card ≤ (k + 1) / 2 + 1 := small_card n k
      have hlin : ∀ l, 5 ≤ l → 2 * l + 6 ≤ 2 ^ l := fun l hl => by
        induction l, hl using Nat.le_induction with
        | base => decide
        | succ l _ ih => rw [pow_succ]; omega
      have h64 : (k + 3) * (p * q) ≤ 64 ^ L.card := by
        have h1 : p * q ≤ 2 ^ (k + 2) * 2 ^ (k + 2) :=
          Nat.mul_le_mul (Nat.le_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hq)
        have h2 : k + 3 ≤ 2 ^ L.card := (show k + 3 ≤ 2 * L.card + 6 by omega).trans (hlin _ (by omega))
        calc (k + 3) * (p * q)
            ≤ 2 ^ L.card * (2 ^ (k + 2) * 2 ^ (k + 2)) := Nat.mul_le_mul h2 h1
          _ = 2 ^ (L.card + (k + 2) + (k + 2)) := by rw [← pow_add, ← pow_add, ← add_assoc]
          _ ≤ 2 ^ (6 * L.card) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 64 ^ L.card := by rw [pow_mul]; norm_num
      have hbig : 64 ^ L.card ≤ ∏ r ∈ L, r :=
        pow_card_le_prod L id 64 fun x hx => by have := (mem_filter.mp hx).2; dsimp; omega
      refine ⟨p, q, (Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hq).2, hd, hpn, hqn, ?_⟩
      calc (k + 3) * (∏ r ∈ S, r) * p * q
          = (∏ r ∈ S, r) * ((k + 3) * (p * q)) := by ring
        _ ≤ (∏ r ∈ S, r) * 64 ^ L.card := Nat.mul_le_mul_left _ h64
        _ ≤ (∏ r ∈ S, r) * (∏ r ∈ L, r) := Nat.mul_le_mul_left _ hbig
        _ ≤ n := hprod

private lemma crt_rep {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : ¬p ∣ n) (hqn : ¬q ∣ n)
    (hsize : (n.primeFactors.card + 3) * (∏ r ∈ n.primeFactors.filter (· ≤ n.primeFactors.card + 1), r) * p * q ≤ n) :
    Rep n := by
  classical
  let k := n.primeFactors.card
  let S := n.primeFactors.filter (· ≤ k + 1)
  let B := ∏ r ∈ S, r
  have hb : B ∣ n := (prod_dvd_prod_of_subset S _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hB : 0 < B := Nat.pos_of_dvd_of_pos hb hn
  have hpair := (Nat.coprime_primes hp hq).mpr hpq
  let t := Nat.chineseRemainder hpair 0 n
  have hcross : B.Coprime (p * q) :=
    ((hp.coprime_iff_not_dvd.mpr hpn).coprime_dvd_right hb).symm.mul_right
      ((hq.coprime_iff_not_dvd.mpr hqn).coprime_dvd_right hb).symm
  let x := Nat.chineseRemainder hcross 1 t
  let M := B * (p * q)
  have hM : 0 < M := Nat.mul_pos hB (Nat.mul_pos hp.pos hq.pos)
  have hxlt : (x : ℕ) < M := Nat.chineseRemainder_lt_mul hcross 1 t hB.ne' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  let F (i : Fin (k + 1)) : ℕ := x.val + (i.val + 1) * M
  have hfm (i) : F i ≡ x.val [MOD M] := Nat.add_mul_modulus_modEq_iff.mpr rfl
  have hfb (i) : F i ≡ 1 [MOD B] := ((hfm i).of_dvd (dvd_mul_right _ _)).trans x.property.1
  have hfp (i) : p ∣ F i := Nat.modEq_zero_iff_dvd.mp <|
    ((hfm i).of_dvd ((dvd_mul_right p q).trans (dvd_mul_left _ _))).trans
      ((x.property.2.of_dvd (dvd_mul_right p q)).trans t.property.1)
  have hfq (i) : F i ≡ n [MOD q] :=
    ((hfm i).of_dvd ((dvd_mul_left q p).trans (dvd_mul_left _ _))).trans
      ((x.property.2.of_dvd (dvd_mul_left q p)).trans t.property.2)
  have hgood : ∃ i, (F i).Coprime n := by
    by_contra! hall
    have bad (i : Fin (k + 1)) : ∃ r : n.primeFactors, (r : ℕ) ∣ F i := by
      obtain ⟨r, hr, hri, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hall i)
      exact ⟨⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.ne'⟩⟩, hri⟩
    choose bp bd using bad
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bp (by simp [k])
    let r := (bp i : ℕ)
    obtain ⟨hr, hrn, _⟩ := Nat.mem_primeFactors.mp (bp i).property
    have hrB : ¬r ∣ B := fun hd => hr.not_dvd_one <|
      Nat.modEq_zero_iff_dvd.mp (((hfb i).of_dvd hd).symm.trans (bd i).modEq_zero_nat)
    have hrl : k + 1 < r := by
      by_contra! hle
      exact hrB (dvd_prod_of_mem id (mem_filter.mpr ⟨(bp i).property, hle⟩))
    have hrM : r.Coprime M := (hr.coprime_iff_not_dvd.mpr hrB).mul_right
      (((Nat.coprime_primes hr hp).mpr (by rintro rfl; exact hpn hrn)).mul_right
        ((Nat.coprime_primes hr hq).mpr (by rintro rfl; exact hqn hrn)))
    have hdj : r ∣ F j := by change (bp i : ℕ) ∣ F j; rw [he]; exact bd j
    have hmod : i.val ≡ j.val [MOD r] := Nat.ModEq.add_right_cancel' 1 <|
      Nat.ModEq.cancel_right_of_coprime hrM <| Nat.ModEq.add_left_cancel' x.val <|
        (bd i).modEq_zero_nat.trans hdj.zero_modEq_nat
    exact hij (Fin.ext <| hmod.eq_of_lt_of_lt (i.isLt.trans hrl) (j.isLt.trans hrl))
  obtain ⟨i, hc⟩ := hgood
  have hbound : (k + 3) * M ≤ n := by simpa [k, B, S, M, mul_assoc] using hsize
  have hpM : p < M := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos) (Nat.le_of_dvd hM (dvd_mul_left _ _))
  have hqM : q ≤ M := Nat.le_of_dvd hM ((dvd_mul_left q p).trans (dvd_mul_left _ _))
  have hlo : p < F i := by have := Nat.mul_le_mul_right M (show 1 ≤ i.val + 1 by omega); dsimp [F]; omega
  have hup : F i < (k + 2) * M := by
    have := Nat.mul_le_mul_right M (show i.val + 1 ≤ k + 1 by omega); dsimp [F]; nlinarith
  have hsmall : F i ≤ n := by nlinarith
  have hmore : q < n - F i := by
    have hstep : (k + 2) * M + M ≤ n := by linarith
    omega
  exact ⟨F i, n - F i, hp.one_lt.trans hlo, Nat.not_prime_of_dvd_of_lt (hfp i) hp.two_le hlo,
    hq.one_lt.trans hmore,
    Nat.not_prime_of_dvd_of_lt ((Nat.modEq_iff_dvd' hsmall).mp (hfq i)) hq.two_le hmore,
    (Nat.coprime_sub_self_right hsmall).mpr hc, by omega⟩

private def smallPrimes : List ℕ :=
  (List.range 289).filter (fun x => 17 ≤ x && [2, 3, 5, 7, 11, 13].all (x % · ≠ 0))

private def semiPrimes : List (ℕ × ℕ) :=
  smallPrimes.flatMap fun p => (smallPrimes.filter (fun s => p ≤ s && p * s < 4980)).map (p, ·)

private def pick5 (q r : ℕ) : List (ℕ × ℕ) :=
  semiPrimes.foldl (fun acc x =>
    if acc.length < 5 && (x.1 * x.2) % q = r && acc.all (fun y => (x.1 * x.2).gcd (y.1 * y.2) = 1)
    then x :: acc else acc) []

private def moduli : List ℕ := [3, 5, 7, 11, 13, 17, 19]

private def okRow (q r : ℕ) : Bool :=
  let xs := pick5 q r
  xs.length == 5 &&
  xs.Pairwise (fun x y => (x.1 * x.2).gcd (y.1 * y.2) = 1) &&
  xs.all fun x => 17 ≤ x.1 && 17 ≤ x.2 && x.1 * x.2 + q < 5000 && (x.1 * x.2) % q = r &&
    [2, 3, 5, 7, 11, 13].all (fun d => x.1 % d ≠ 0 && x.2 % d ≠ 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma rows_ok : moduli.all (fun q => (List.range q).all fun r => r == 0 || okRow q r) = true := by
  decide +kernel

private lemma ge17_of_no_small_dvd {r m : ℕ} (hr : r.Prime) (hrm : r ∣ m)
    (h : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), m % d ≠ 0) : 17 ≤ r := by
  by_contra! hlt
  have hmem : r ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
    have := hr.two_le
    interval_cases r <;> first | decide | exact absurd hr (by decide)
  exact h r hmem (Nat.mod_eq_zero_of_dvd (hrm))

private lemma mod_rep {n : ℕ} (hn : 5000 ≤ n) (hu : n < 1000000) : Rep n := by
  have hqex : ∃ q ∈ moduli, n % q ≠ 0 := by
    by_contra! hall
    have hdvd : ∀ l : List ℕ, l.Pairwise Nat.Coprime → (∀ x ∈ l, x ∣ n) → l.prod ∣ n := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        intro hp h; obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
        exact (Nat.coprime_list_prod_right_iff.mpr h1).mul_dvd_of_dvd_of_dvd
          (h a (by simp)) (ih h2 fun b hb => h b (by simp [hb]))
    have hle := Nat.le_of_dvd (by omega)
      (hdvd moduli (by decide) fun q hq => Nat.dvd_of_mod_eq_zero (hall q hq))
    change 4849845 ≤ n at hle; omega
  obtain ⟨q, hqm, hqr⟩ := hqex
  have hqpos : 0 < q := by simp [moduli] at hqm; omega
  have hq2 : 2 ≤ q := by simp [moduli] at hqm; omega
  have hok : okRow q (n % q) = true := by
    have h1 := List.all_eq_true.mp rows_ok q hqm
    have h2 := List.all_eq_true.mp h1 (n % q) (List.mem_range.mpr (Nat.mod_lt n hqpos))
    simp [hqr] at h2; exact h2
  simp only [okRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hlen, hpair⟩, hall⟩ := hok
  have hcop : ∃ x ∈ pick5 q (n % q), (x.1 * x.2).Coprime n := by
    by_contra! hbad
    let xs := pick5 q (n % q)
    have hget (i : Fin 5) : ∃ r ∈ n.primeFactors, 17 ≤ r ∧ r ∣ (xs.get (i.cast hlen.symm)).1 * (xs.get (i.cast hlen.symm)).2 := by
      let x := xs.get (i.cast hlen.symm)
      have hx : x ∈ xs := List.get_mem _ _
      obtain ⟨r, hr, hrx, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hbad x hx)
      have hprop := hall x hx
      refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩, ?_, hrx⟩
      rcases hr.dvd_mul.mp hrx with h1 | h2
      · exact ge17_of_no_small_dvd hr h1 fun d hd => (hprop.2 d hd).1
      · exact ge17_of_no_small_dvd hr h2 fun d hd => (hprop.2 d hd).2
    choose f hf using hget
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne' : (i.cast hlen.symm : Fin xs.length) ≠ j.cast hlen.symm := fun h => hne (by ext; simpa using congrArg Fin.val h)
      have hcp : ((xs.get (i.cast hlen.symm)).1 * (xs.get (i.cast hlen.symm)).2).Coprime
                 ((xs.get (j.cast hlen.symm)).1 * (xs.get (j.cast hlen.symm)).2) := by
        have hp := List.pairwise_iff_get.mp hpair
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
        · exact hp _ _ hlt
        · exact Nat.Coprime.symm (hp _ _ hgt)
      have hd : f i ∣ Nat.gcd ((xs.get (i.cast hlen.symm)).1 * (xs.get (i.cast hlen.symm)).2)
                              ((xs.get (j.cast hlen.symm)).1 * (xs.get (j.cast hlen.symm)).2) :=
        Nat.dvd_gcd (hf i).2.2 (hij ▸ (hf j).2.2)
      rw [hcp] at hd
      exact (Nat.prime_of_mem_primeFactors (hf i).1).not_dvd_one hd
    have hsub : (univ.image f) ⊆ n.primeFactors := fun r hr => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr; exact (hf i).1
    have hpow : 17 ^ 5 ≤ ∏ r ∈ univ.image f, r := by
      have hc : (univ.image f).card = 5 := by rw [card_image_of_injective _ hinj, card_fin]
      have h1 := pow_card_le_prod (univ.image f) id 17 fun r hr => by obtain ⟨i, _, rfl⟩ := mem_image.mp hr; exact (hf i).2.1
      rwa [hc] at h1
    have hle : ∏ r ∈ univ.image f, r ≤ n :=
      (prod_le_prod_of_subset_of_one_le' hsub fun r hr _ => (Nat.prime_of_mem_primeFactors hr).one_le).trans
        (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
    omega
  obtain ⟨⟨u, v⟩, hmem, hc⟩ := hcop
  have hp := hall (u, v) hmem
  have h1 : 17 ≤ u := hp.1.1.1.1
  have h2 : 17 ≤ v := hp.1.1.1.2
  have h3 : u * v + q < 5000 := hp.1.1.2
  have h4 : (u * v) % q = n % q := hp.1.2
  have hdiv : q ∣ n - u * v := (Nat.modEq_iff_dvd' (by omega)).mp h4
  refine ⟨u * v, n - u * v, by nlinarith,
    Nat.not_prime_of_dvd_of_lt (dvd_mul_right u v) (by omega) (by nlinarith),
    by omega, Nat.not_prime_of_dvd_of_lt hdiv hq2 (by omega),
    (Nat.coprime_sub_self_right (by omega)).mpr hc, by omega⟩

private def smallA : List (ℕ × ℕ) :=
  [(17, 17), (19, 23), (11, 11), (11, 13), (13, 13), (13, 17),
   (11, 19), (11, 17), (23, 31), (23, 23), (3, 7), (13, 23)]

private def smallD : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def smallOK (n : ℕ) : Bool :=
  smallA.any fun (u, v) =>
    let a := u * v
    a < n && a.gcd n = 1 && smallD.any fun d => d < n - a && (n - a) % d = 0

private lemma small_cov : ∀ i : Fin 2394, smallOK (2 * (106 + i.val)) = true := by decide +kernel

private lemma small_rep {n : ℕ} (hn : 210 < n) (he : Even n) (hu : n < 5000) : Rep n := by
  obtain ⟨k, rfl⟩ := he
  have h := small_cov ⟨k - 106, by omega⟩
  rw [show 2 * (106 + (k - 106)) = k + k by omega] at h
  simp only [smallOK, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨u, v⟩, huv, ⟨⟨hlt, hcop⟩, ⟨d, hd, hdb, hmod⟩⟩⟩ := h
  dsimp only at hlt hcop hdb hmod
  have hu2 : 2 ≤ u ∧ 2 ≤ v := by simp [smallA] at huv; rcases huv with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  have hd2 : 2 ≤ d := by simp [smallD] at hd; rcases hd with h | h | h | h | h | h | h | h | h | h <;> omega
  refine ⟨u * v, k + k - u * v, by nlinarith,
    Nat.not_prime_of_dvd_of_lt (dvd_mul_right u v) hu2.1 (by nlinarith),
    by omega, Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd2 hdb,
    (Nat.coprime_sub_self_right (by omega)).mpr hcop, by omega⟩

end ShortA080289

theorem OMA.solution : type_of% @OMA.S_oeis_a080289.main := by
  intro n hn he
  by_cases h1 : n < 5000
  · exact ShortA080289.small_rep hn he h1
  · by_cases h2 : n < 1000000
    · exact ShortA080289.mod_rep (by omega) h2
    · obtain ⟨p, q, hp, hq, hpq, hpn, hqn, hs⟩ := ShortA080289.find_primes (n := n) (by omega)
      exact ShortA080289.crt_rep (by omega) hp hq hpq hpn hqn hs
