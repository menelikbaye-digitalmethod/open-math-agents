import OMAStatements.S_mo_283944

private lemma modEq_one_of_dvd {a m : ℕ} (ha : 1 ≤ a) (h : m ∣ a - 1) : a ≡ 1 [MOD m] := by
  obtain ⟨q, hq⟩ := h
  rw [show a = 1 + q * m by rw [mul_comm]; omega, Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma dvd_choose_of_mod_lt {r k A B : ℕ} (hr : r.Prime) (hk : 0 < k) (hBA : B ≤ A)
    (hlt : A % r ^ k < B % r ^ k) : r ∣ Nat.choose A B := by
  have hfac := Nat.factorization_choose hr hBA (b := max (k + 1) (Nat.log r A + 1)) (by omega)
  refine Nat.dvd_of_factorization_pos (hfac ▸ Finset.card_pos.mpr ⟨k, ?_⟩).ne'
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hk, by omega⟩, ?_⟩
  by_contra! h
  have hadd : A % r ^ k = (B % r ^ k + (A - B) % r ^ k) % r ^ k := by
    conv_lhs => rw [← Nat.add_sub_of_le hBA, Nat.add_mod]
  rw [Nat.mod_eq_of_lt h] at hadd
  linarith [Nat.zero_le ((A - B) % r ^ k)]

private lemma pow_sub_one_eq_mul_geom_sum {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    x ^ n - 1 = (x - 1) * ∑ i ∈ Finset.range n, x ^ i := by
  zify [hx, Nat.one_le_pow n x (by omega)]
  rw [mul_comm, geom_sum_mul]

private lemma lte_prime {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : 1 < x) (hrx : r ∣ x - 1) :
    (x ^ r - 1).factorization r = (x - 1).factorization r + 1 := by
  let S := ∑ i ∈ Finset.range r, x ^ i
  have hgeom : x ^ r - 1 = (x - 1) * S := pow_sub_one_eq_mul_geom_sum (by omega) r
  have hS_mod : (S : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    let y := x - 1
    have hy2 : (y : ZMod (r ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd hrx 2
    have hpow : ∀ i : ℕ, (x : ZMod (r ^ 2)) ^ i = 1 + (i : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hxy : (x : ZMod (r ^ 2)) = 1 + (y : ZMod (r ^ 2)) := by
          rw [show x = 1 + y by omega]
          push_cast
          rfl
        rw [pow_succ (x : ZMod (r ^ 2)) i, ih, hxy]
        push_cast
        linear_combination (i : ZMod (r ^ 2)) * hy2
    have hsum : (S : ZMod (r ^ 2)) =
        (r : ZMod (r ^ 2)) + ((∑ i ∈ Finset.range r, i : ℕ) : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) := by
      simp only [S, Nat.cast_sum, Nat.cast_pow, hpow, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    have htri : r ∣ ∑ i ∈ Finset.range r, i := by
      rw [Finset.sum_range_id]
      have hodd : 2 ∣ r - 1 := by
        rcases hr.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hr2
        · omega
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k, ?_⟩
      rw [hk, show r * (2 * k) = r * k * 2 by ring, Nat.mul_div_cancel _ (by decide)]
    have hzero : (((∑ i ∈ Finset.range r, i) * y : ℕ) : ZMod (r ^ 2)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, sq]
      exact mul_dvd_mul htri hrx
    rw [hsum, ← Nat.cast_mul, hzero, add_zero]
  have hS_ndvd : ¬ r ^ 2 ∣ S := by
    intro h
    have hd : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp
      (hS_mod ▸ (ZMod.natCast_eq_zero_iff S (r ^ 2)).mpr h)
    have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hd
    nlinarith [hr.one_lt]
  have hS_ne : S ≠ 0 := fun h => hS_ndvd (h ▸ dvd_zero _)
  have hS_dvd : r ∣ S := by
    have hme1 := ((ZMod.natCast_eq_natCast_iff S r (r ^ 2)).mp hS_mod).of_dvd (dvd_pow_self r (by omega))
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hme1; simpa using hme1)
  have hS_fac : S.factorization r = 1 := by
    have h1 : 1 ≤ S.factorization r :=
      (hr.pow_dvd_iff_le_factorization hS_ne).mp (by simpa using hS_dvd)
    have h2 : ¬ 2 ≤ S.factorization r := by
      rw [← hr.pow_dvd_iff_le_factorization hS_ne]; exact hS_ndvd
    omega
  rw [hgeom, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply, hS_fac]

private lemma lte {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∀ d : ℕ, d ≠ 0 → 1 < x → r ∣ x - 1 →
      (x ^ d - 1).factorization r = (x - 1).factorization r + d.factorization r := by
  intro d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    intro hd hx hrx
    by_cases hrd : r ∣ d
    · obtain ⟨m, rfl⟩ := hrd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hd
      have hmlt : m < r * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hr.one_lt
      have hxr1 : 1 < x ^ r := Nat.one_lt_pow hr.ne_zero hx
      have hrxr : r ∣ x ^ r - 1 := dvd_trans hrx (Nat.sub_one_dvd_pow_sub_one x r)
      rw [pow_mul, ih m hmlt hm0 hxr1 hrxr, lte_prime hr hr2 hx hrx,
        Nat.factorization_mul hr.ne_zero hm0, Finsupp.add_apply, hr.factorization_self]
      omega
    · have hgeom : x ^ d - 1 = (x - 1) * ∑ i ∈ Finset.range d, x ^ i :=
        pow_sub_one_eq_mul_geom_sum (by omega) d
      have hS_ndvd : ¬ r ∣ ∑ i ∈ Finset.range d, x ^ i := by
        intro h
        have hx1 : (x : ZMod r) = 1 := by
          have hZ := (ZMod.natCast_eq_natCast_iff x 1 r).mpr (modEq_one_of_dvd (by omega) hrx)
          simpa using hZ
        have hZ : ((∑ i ∈ Finset.range d, x ^ i : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff _ r).mpr h
        simp only [Nat.cast_sum, Nat.cast_pow, hx1, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one] at hZ
        exact hrd ((ZMod.natCast_eq_zero_iff d r).mp hZ)
      have hS_ne : ∑ i ∈ Finset.range d, x ^ i ≠ 0 := fun h => hS_ndvd (h ▸ dvd_zero _)
      rw [hgeom, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hS_ndvd, Nat.factorization_eq_zero_of_not_dvd hrd]

private lemma coset_bij {r s k X C : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hs : 1 ≤ s) (hsk : s < k)
    (hX1 : 1 < X) (hX : (X - 1).factorization r = s) (hCr : ¬ r ∣ C) :
    Set.InjOn (fun t => C * X ^ t % r ^ k) (Finset.range (r ^ (k - s))) ∧
      Finset.image (fun t => C * X ^ t % r ^ k) (Finset.range (r ^ (k - s))) =
      Finset.image (fun j => C % r ^ s + j * r ^ s) (Finset.range (r ^ (k - s))) := by
  have hrX : r ∣ X - 1 := by
    have : r ^ 1 ∣ X - 1 := (hr.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    simpa using this
  have hrsX : r ^ s ∣ X - 1 := (hr.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hXr : ¬ r ∣ X := by
    intro h
    have hsub : r ∣ X - (X - 1) := Nat.dvd_sub h hrX
    rw [Nat.sub_sub_self (by omega)] at hsub
    exact hr.not_dvd_one hsub
  have hinj : Set.InjOn (fun t => C * X ^ t % r ^ k) (Finset.range (r ^ (k - s))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    by_contra hne
    suffices h : ∀ a b, a < b → b < r ^ (k - s) → C * X ^ a % r ^ k ≠ C * X ^ b % r ^ k by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h t₁ t₂ hlt ht₂ heq
      · exact h t₂ t₁ hlt ht₁ heq.symm
    intro t₁ t₂ hlt ht₂ heq
    let d := t₂ - t₁
    have hd0 : 0 < d := by omega
    have hmul_eq : C * X ^ t₂ - C * X ^ t₁ = C * X ^ t₁ * (X ^ d - 1) := by
      rw [show C * X ^ t₂ = C * X ^ t₁ * X ^ d by
        rw [mul_assoc, ← pow_add, show t₁ + d = t₂ by omega], Nat.mul_sub_one]
    have hdvd_diff : r ^ k ∣ C * X ^ t₂ - C * X ^ t₁ := by
      have hle : C * X ^ t₁ ≤ C * X ^ t₂ :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) hlt.le)
      obtain ⟨q, hq⟩ := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr heq)
      have hZ : ((C * X ^ t₂ - C * X ^ t₁ : ℕ) : ℤ) = (r ^ k : ℕ) * q := by
        rw [Nat.cast_sub hle]; exact hq
      exact Int.natCast_dvd_natCast.mp ⟨q, by exact_mod_cast hZ⟩
    rw [hmul_eq] at hdvd_diff
    have hcop : Nat.Coprime (r ^ k) (C * X ^ t₁) :=
      ((hr.coprime_iff_not_dvd.mpr hCr).mul_right
        ((hr.coprime_iff_not_dvd.mpr hXr).pow_right t₁)).pow_left k
    have hXd1 : 1 < X ^ d := Nat.one_lt_pow hd0.ne' hX1
    have hfac_le : k ≤ (X ^ d - 1).factorization r :=
      (hr.pow_dvd_iff_le_factorization (by omega)).mp (hcop.dvd_of_dvd_mul_left hdvd_diff)
    rw [lte hr hr2 d hd0.ne' hX1 hrX, hX] at hfac_le
    have hle_d : r ^ (k - s) ≤ d :=
      Nat.le_of_dvd hd0 ((hr.pow_dvd_iff_le_factorization hd0.ne').mpr (by omega))
    omega
  refine ⟨hinj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    refine Finset.mem_image.mpr ⟨(C * X ^ t % r ^ k) / r ^ s, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (pow_pos hr.pos s)]
      have hlt := Nat.mod_lt (C * X ^ t) (pow_pos hr.pos k)
      have hpow : r ^ k = r ^ (k - s) * r ^ s := by rw [← pow_add, show k - s + s = k by omega]
      linarith
    · have hCmod : C * X ^ t ≡ C [MOD r ^ s] := by
        simpa using ((modEq_one_of_dvd (by omega) hrsX).pow t).mul_left C
      have hrem : (C * X ^ t % r ^ k) % r ^ s = C % r ^ s := by
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hsk.le)]; exact hCmod
      rw [← hrem, mul_comm (_ / _), Nat.mod_add_div]
  · rw [Finset.card_image_of_injOn hinj]
    exact Finset.card_image_le

private lemma sum_pow_mod {r s s' k X : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hs : 1 ≤ s) (hs' : s' ≤ s)
    (hsk : s < k) (hX1 : 1 < X) (hX : (X - 1).factorization r = s) :
    2 * ∑ m ∈ Finset.range (r ^ (k - s')), (X ^ m % r ^ k) =
      r ^ (k - s') * (2 + r ^ k - r ^ s) := by
  have hrX : r ∣ X - 1 := by
    have : r ^ 1 ∣ X - 1 := (hr.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    simpa using this
  let N := r ^ (k - s)
  have hN0 : N ≠ 0 := (pow_pos hr.pos (k - s)).ne'
  have hper : ∀ m, X ^ (m + N) % r ^ k = X ^ m % r ^ k := by
    intro m
    have hfac : (X ^ N - 1).factorization r = k := by
      rw [lte hr hr2 N hN0 hX1 hrX, hX, hr.factorization_pow, Finsupp.single_eq_same]
      omega
    have hXN1 : 1 < X ^ N := Nat.one_lt_pow hN0 hX1
    have hXN : X ^ N ≡ 1 [MOD r ^ k] :=
      modEq_one_of_dvd (by omega) ((hr.pow_dvd_iff_le_factorization (by omega)).mpr hfac.ge)
    rw [pow_add]
    exact (Nat.ModEq.mul_left (X ^ m) hXN).trans (by simp [Nat.ModEq.refl])
  have hshift : ∀ q t : ℕ, X ^ (q * N + t) % r ^ k = X ^ t % r ^ k := by
    intro q t
    induction q with
    | zero => simp
    | succ q' ihq =>
      rw [Nat.succ_mul, show q' * N + N + t = (q' * N + t) + N by omega, hper, ihq]
  have hsplit : ∀ q : ℕ, ∑ m ∈ Finset.range (q * N), (X ^ m % r ^ k) =
      q * ∑ m ∈ Finset.range N, (X ^ m % r ^ k) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [hshift]
      ring
  have hpow_eq : r ^ (k - s') = r ^ (s - s') * N := by
    dsimp [N]; rw [← pow_add]; congr 1; omega
  rw [hpow_eq, hsplit]
  obtain ⟨hinj, himg⟩ := coset_bij hr hr2 hs hsk hX1 hX hr.not_dvd_one
  have hinj2 : Set.InjOn (fun j => 1 % r ^ s + j * r ^ s) (Finset.range N) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos s) (Nat.add_left_cancel h)
  have hsum_eq : ∑ m ∈ Finset.range N, (X ^ m % r ^ k) =
      ∑ j ∈ Finset.range N, (1 + j * r ^ s) := by
    have h1 := Finset.sum_image (f := id) (g := fun t => 1 * X ^ t % r ^ k) hinj
    have h2 := Finset.sum_image (f := id) (g := fun j => 1 % r ^ s + j * r ^ s) hinj2
    simp only [id, one_mul] at h1 h2 himg
    rw [Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hr.one_lt)] at h2 himg
    rw [← h1, himg, ← h2]
  have hsum_val : 2 * ∑ j ∈ Finset.range N, (1 + j * r ^ s) = N * (2 + r ^ k - r ^ s) := by
    have haux : ∀ M : ℕ, 2 * ∑ j ∈ Finset.range M, (1 + j * r ^ s) =
        2 * M + M * (M - 1) * r ^ s := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases M with
        | zero => simp
        | succ M' => simp only [Nat.add_sub_cancel]; ring
    rw [haux]
    have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hr.pos
    have hNr : N * r ^ s = r ^ k := by dsimp [N]; rw [← pow_add, show k - s + s = k by omega]
    have hle : r ^ s ≤ r ^ k := Nat.pow_le_pow_right hr.pos hsk.le
    zify [hN1, hle, show r ^ s ≤ 2 + r ^ k by omega]
    have hNrZ : (N : ℤ) * (r ^ s : ℤ) = (r ^ k : ℤ) := by exact_mod_cast hNr
    linear_combination (N : ℤ) * hNrZ
  rw [hsum_eq, ← mul_assoc, mul_comm 2, mul_assoc, hsum_val, ← mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_283944.main := by
  intro p q r hr hrp hpq hq1
  have hr2 : r ≠ 2 := by omega
  have hr_sub : 0 < r - 1 := by omega
  let A := p ^ (r - 1)
  let B := q ^ (r - 1)
  have hBA : B < A := Nat.pow_lt_pow_left hpq hr_sub.ne'
  have hB1 : 1 < B := Nat.one_lt_pow hr_sub.ne' hq1
  have hA1 : 1 < A := lt_trans hB1 hBA
  have hflt : ∀ x, 0 < x → x < r → r ∣ x ^ (r - 1) - 1 := by
    intro x hx0 hxr
    have : Fact r.Prime := ⟨hr⟩
    have hxZ : (x : ZMod r) ≠ 0 := fun h =>
      absurd (Nat.le_of_dvd hx0 ((ZMod.natCast_eq_zero_iff x r).mp h)) (not_le_of_gt hxr)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx0)]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hxZ, sub_self]
  have hrA : r ∣ A - 1 := hflt p (by omega) hrp
  have hrB : r ∣ B - 1 := hflt q (by omega) (lt_trans hpq hrp)
  let a := (A - 1).factorization r
  let b := (B - 1).factorization r
  have ha1 : 1 ≤ a := (hr.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hrA)
  have hb1 : 1 ≤ b := (hr.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hrB)
  have hfinish : ∀ m k, 0 < m → 0 < k → A ^ m % r ^ k < B ^ m % r ^ k →
      ∃ n, 0 < n ∧ r ∣ Nat.choose (p ^ n) (q ^ n) := by
    intro m k hm hk hlt
    refine ⟨m * (r - 1), Nat.mul_pos hm hr_sub, ?_⟩
    have hpn : p ^ (m * (r - 1)) = A ^ m := by dsimp [A]; rw [mul_comm, pow_mul]
    have hqn : q ^ (m * (r - 1)) = B ^ m := by dsimp [B]; rw [mul_comm, pow_mul]
    rw [hpn, hqn]
    exact dvd_choose_of_mod_lt hr hk (Nat.pow_le_pow_left hBA.le m) hlt
  by_cases hab : a < b
  · let D := r ^ (b - a)
    have hD0 : D ≠ 0 := (pow_pos hr.pos (b - a)).ne'
    let X := A ^ D
    have hX1 : 1 < X := Nat.one_lt_pow hD0 hA1
    have hX : (X - 1).factorization r = b := by
      rw [lte hr hr2 D hD0 hA1 hrA, hr.factorization_pow, Finsupp.single_eq_same]
      change a + (b - a) = b; omega
    have hAr : ¬ r ∣ A := by
      intro h
      have h1 : r ∣ A - (A - 1) := Nat.dvd_sub h hrA
      rw [Nat.sub_sub_self (by omega)] at h1
      exact hr.not_dvd_one h1
    have himg := (coset_bij hr hr2 hb1 (Nat.lt_succ_self b) hX1 hX hAr).2
    have hmem : A % r ^ b ∈ Finset.image (fun j => A % r ^ b + j * r ^ b)
        (Finset.range (r ^ (b + 1 - b))) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hr.pos _), by simp⟩
    rw [← himg] at hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    let m := 1 + t * D
    refine hfinish m (b + 1) (by omega) (by omega) ?_
    have hAm : A ^ m % r ^ (b + 1) = A % r ^ b := by
      dsimp [m]; rw [pow_add, pow_one, mul_comm t, pow_mul]; exact ht
    have hBm : B ^ m % r ^ (b + 1) = B % r ^ (b + 1) := by
      have hBD1 : 1 < B ^ D := Nat.one_lt_pow hD0 hB1
      have hfac : b + 1 ≤ (B ^ D - 1).factorization r := by
        rw [lte hr hr2 D hD0 hB1 hrB, hr.factorization_pow, Finsupp.single_eq_same]
        change b + 1 ≤ b + (b - a); omega
      have hmod1 : B ^ D ≡ 1 [MOD r ^ (b + 1)] :=
        modEq_one_of_dvd (by omega) ((hr.pow_dvd_iff_le_factorization (by omega)).mpr hfac)
      dsimp [m]; rw [pow_add, pow_one, mul_comm t, pow_mul]
      exact (Nat.ModEq.mul_left B (hmod1.pow t)).trans (by simp [Nat.ModEq.refl])
    have hB_ge : r ^ b ≤ B % r ^ (b + 1) := by
      have hrb : r ^ b ∣ B - 1 := (hr.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      have hrb1 : ¬ r ^ (b + 1) ∣ B - 1 := by
        rw [hr.pow_dvd_iff_le_factorization (by omega)]
        change ¬ b + 1 ≤ b; omega
      have hmod_b : (B % r ^ (b + 1)) % r ^ b = 1 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r (Nat.le_succ b))]
        have := modEq_one_of_dvd (by omega) hrb
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hr.one_lt)] at this
      by_contra! hlt
      have hB1' : B % r ^ (b + 1) = 1 := by rwa [Nat.mod_eq_of_lt hlt] at hmod_b
      apply hrb1
      have hZ : ((B - 1 : ℕ) : ℤ) ≡ 0 [ZMOD (r ^ (b + 1) : ℕ)] := by
        rw [Nat.cast_sub (by omega)]
        have hme : (B : ℤ) ≡ (1 : ℤ) [ZMOD (r ^ (b + 1) : ℕ)] :=
          Int.natCast_modEq_iff.mpr (by
            rw [Nat.ModEq, hB1', Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hr.one_lt)])
        simpa using hme.sub_right 1
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hZ)
    rw [hAm, hBm]
    exact lt_of_lt_of_le (Nat.mod_lt A (pow_pos hr.pos b)) hB_ge
  · push Not at hab
    let k := max A a + 1
    have hak : a < k := by omega
    have hbk : b < k := by omega
    have hArk : A < r ^ k := lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_pow_self hr.one_lt))
    have hBrk : B < r ^ k := lt_trans hBA hArk
    have hsumA := sum_pow_mod hr hr2 ha1 hab hak hA1 rfl
    have hsumB := sum_pow_mod hr hr2 hb1 le_rfl hbk hB1 rfl
    have hsum_le : ∑ m ∈ Finset.range (r ^ (k - b)), (A ^ m % r ^ k) ≤
        ∑ m ∈ Finset.range (r ^ (k - b)), (B ^ m % r ^ k) := by
      have hpow_le : r ^ b ≤ r ^ a := Nat.pow_le_pow_right hr.pos hab
      have h2 : 2 * ∑ m ∈ Finset.range (r ^ (k - b)), (A ^ m % r ^ k) ≤
          2 * ∑ m ∈ Finset.range (r ^ (k - b)), (B ^ m % r ^ k) := by
        rw [hsumA, hsumB]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hex : ∃ m ∈ Finset.range (r ^ (k - b)), A ^ m % r ^ k < B ^ m % r ^ k := by
      by_contra! hall
      have hlt_sum : ∑ m ∈ Finset.range (r ^ (k - b)), (B ^ m % r ^ k) <
          ∑ m ∈ Finset.range (r ^ (k - b)), (A ^ m % r ^ k) := by
        apply Finset.sum_lt_sum hall
        refine ⟨1, Finset.mem_range.mpr (Nat.one_lt_pow (by omega) hr.one_lt), ?_⟩
        rw [pow_one, pow_one, Nat.mod_eq_of_lt hBrk, Nat.mod_eq_of_lt hArk]
        exact hBA
      omega
    rcases hex with ⟨m, _, hm_lt⟩
    have hm0 : 0 < m := by
      by_contra! h0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp at hm_lt
    exact hfinish m k hm0 (by omega) hm_lt
