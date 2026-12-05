import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2.R2.H1

1. By the Chinese Remainder Theorem over primes `p ≤ M - 1`, choose `i < Q` so that for every
   prime `p ≤ M - 1` with `e = v_p(d)` and `k = Nat.log p (M - 1)`,
   `(a + d * i) / p ^ e ≡ p ^ (2 * k + 1) - 1 [MOD p ^ (2 * k + 1)]`.
   Setting `n = a + d * i`, every `x ∈ (n - M, n]` automatically has at least `k` base-`p` carries
   in positions `Icc (e + k + 2) (e + 2 * k + 1)`, so `v_p(x.centralBinom) ≥ k`.
2. In the interval `(n - M, n]` of length `M`, each prime `p ≤ 2 * M` rules out at most one
   integer (multiples of `p ^ (Nat.log p (M - 1) + 1)` if `p < M`, multiples of `p` if `M ≤ p ≤ 2 * M`).
   Since there are at most `(2 * M).primeCounting < M / L` bad integers, pigeonhole across `M / L`
   disjoint blocks of length `L` yields a clean block `(v, v + L] ⊆ (n - M, n]`.
3. For every `x ∈ (v, v + L]` and every prime `p ∣ x`:
   - `p < M`: `v_p(x) ≤ Nat.log p (M - 1) ≤ v_p(x.centralBinom)`.
   - `M ≤ p ≤ 2 * M`: excluded since `x` is not bad.
   - `2 * M < p`: `p ∣ x` and `r = n - x < M < p / 2` preserve every base-`p` carry from `n` to `x`,
     so `v_p(x) ≤ v_p(n.descFactorial M) ≤ v_p(n.centralBinom) ≤ v_p(x.centralBinom)`.
-/

namespace OMA.Proof_Erdos396_Up75047_H1

open Finset

private lemma exists_crt (S : Finset ℕ) (m : ℕ → ℕ) (r : ℕ → ℕ)
    (hm_pos : ∀ p ∈ S, 0 < m p)
    (hcop : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime (m p) (m q))) :
    ∃ x < ∏ p ∈ S, m p, ∀ p ∈ S, x ≡ r p [MOD m p] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert p S hpS ih =>
    have hm_S : ∀ q ∈ S, 0 < m q := fun q hq => hm_pos q (mem_insert_of_mem hq)
    have hcop_S : Set.Pairwise (S : Set ℕ) (fun q₁ q₂ => Nat.Coprime (m q₁) (m q₂)) :=
      fun q₁ hq₁ q₂ hq₂ hne => hcop (mem_insert_of_mem hq₁) (mem_insert_of_mem hq₂) hne
    obtain ⟨x₀, _, hx₀⟩ := ih hm_S hcop_S
    let M₀ := ∏ q ∈ S, m q
    have hM₀_pos : 0 < M₀ := Finset.prod_pos hm_S
    have hmp_pos : 0 < m p := hm_pos p (mem_insert_self p S)
    have hcop_pM : Nat.Coprime (m p) M₀ :=
      Nat.Coprime.prod_right fun q hq =>
        hcop (mem_insert_self p S) (mem_insert_of_mem hq) (fun h => hpS (h ▸ hq))
    let y := (Nat.chineseRemainder hcop_pM (r p) x₀).1
    have hy_p : y ≡ r p [MOD m p] := (Nat.chineseRemainder hcop_pM (r p) x₀).2.1
    have hy_M : y ≡ x₀ [MOD M₀] := (Nat.chineseRemainder hcop_pM (r p) x₀).2.2
    let x := y % (m p * M₀)
    have hprod_eq : ∏ q ∈ insert p S, m q = m p * M₀ := Finset.prod_insert hpS
    refine ⟨x, ?_, ?_⟩
    · rw [hprod_eq]
      exact Nat.mod_lt y (Nat.mul_pos hmp_pos hM₀_pos)
    · intro q hq
      have hxm : x ≡ y [MOD m p * M₀] := Nat.mod_modEq y (m p * M₀)
      rcases mem_insert.mp hq with rfl | hqS
      · exact (hxm.of_dvd (dvd_mul_right (m q) M₀)).trans hy_p
      · have hqM : m q ∣ M₀ := Finset.dvd_prod_of_mem m hqS
        have hqpM : m q ∣ m p * M₀ := dvd_mul_of_dvd_right hqM (m p)
        exact ((hxm.of_dvd hqpM).trans (hy_M.of_dvd hqM)).trans (hx₀ q hqS)

private lemma dvd_descFactorial_of_mem {n M x : ℕ} (hlo : n - M < x) (hhi : x ≤ n) :
    x ∣ n.descFactorial M := by
  have hsub : n - x < M := by omega
  have hmem : n - x ∈ range M := mem_range.mpr hsub
  have heq : n - (n - x) = x := by omega
  rw [Nat.descFactorial_eq_prod_range]
  have hd := Finset.dvd_prod_of_mem (fun i => n - i) hmem
  rwa [heq] at hd

private lemma carry_count_ge_of_small_prime {p M e k n x : ℕ}
    (hp : p.Prime) (hk : k = Nat.log p (M - 1)) (hM : 2 ≤ M)
    (hlo : n - M < x) (hhi : x ≤ n) (_hx_pos : 0 < x)
    (hmod : (n / p ^ e) % p ^ (2 * k + 1) = p ^ (2 * k + 1) - 1) :
    k ≤ x.centralBinom.factorization p := by
  by_cases hk0 : k = 0
  · rw [hk0]; exact Nat.zero_le _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hp2 : 2 ≤ p := hp.two_le
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  let r := n - x
  have hr_lt : r < M := by omega
  have hxr : x + r = n := by omega
  have hM_lt : M - 1 < p ^ (k + 1) := by
    rw [hk]
    exact Nat.lt_pow_succ_log_self hp.one_lt (M - 1)
  have hr_lt_pow : r < p ^ (k + 1) := by omega
  let rem := p ^ e - n % p ^ e
  have hrem_pos : 1 ≤ rem := by
    have := Nat.mod_lt n hpe_pos
    omega
  have hrem_le : rem ≤ p ^ e := Nat.sub_le _ _
  have hdvd_top : p ^ (e + 2 * k + 1) ∣ n + rem := by
    have hq_div := Nat.div_add_mod (n / p ^ e) (p ^ (2 * k + 1))
    rw [hmod] at hq_div
    have hpe_n := Nat.div_add_mod n (p ^ e)
    have hpm_pos : 1 ≤ p ^ (2 * k + 1) := Nat.one_le_pow _ _ hp.pos
    have h1 : n / p ^ e + 1 = p ^ (2 * k + 1) * ((n / p ^ e) / p ^ (2 * k + 1) + 1) := by
      have hmul : p ^ (2 * k + 1) * ((n / p ^ e) / p ^ (2 * k + 1) + 1) =
          p ^ (2 * k + 1) * ((n / p ^ e) / p ^ (2 * k + 1)) + p ^ (2 * k + 1) := by ring
      omega
    have h2 : n + rem = p ^ e * (n / p ^ e + 1) := by
      have hmul : p ^ e * (n / p ^ e + 1) = p ^ e * (n / p ^ e) + p ^ e := by ring
      have hlt_e : n % p ^ e < p ^ e := Nat.mod_lt n hpe_pos
      omega
    refine ⟨(n / p ^ e) / p ^ (2 * k + 1) + 1, ?_⟩
    rw [h2, h1, ← mul_assoc, ← pow_add, show e + (2 * k + 1) = e + 2 * k + 1 by omega]
  have hbound : 2 * (r + rem) ≤ p ^ (e + k + 2) := by
    rcases Nat.eq_zero_or_pos e with rfl | he1
    · have hrem1 : rem = 1 := by simp only [pow_zero] at hrem_le; omega
      have h2p : 2 * p ^ (k + 1) ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hp2
      have hpow : p * p ^ (k + 1) = p ^ (0 + k + 2) := by
        rw [zero_add, ← pow_succ']
      omega
    · have hle1 : 2 * p ^ e ≤ p ^ (e + k + 1) := by
        calc 2 * p ^ e ≤ p * p ^ e := Nat.mul_le_mul_right _ hp2
          _ = p ^ (e + 1) := (pow_succ' p e).symm
          _ ≤ p ^ (e + k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hle2 : 2 * p ^ (k + 1) ≤ p ^ (e + k + 1) := by
        calc 2 * p ^ (k + 1) ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hp2
          _ = p ^ (k + 2) := (pow_succ' p (k + 1)).symm
          _ ≤ p ^ (e + k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hle3 : 2 * p ^ (e + k + 1) ≤ p ^ (e + k + 2) := by
        calc 2 * p ^ (e + k + 1) ≤ p * p ^ (e + k + 1) := Nat.mul_le_mul_right _ hp2
          _ = p ^ (e + k + 2) := (pow_succ' p (e + k + 1)).symm
      omega
  have hlog : Nat.log p (x + x) < Nat.log p (2 * x) + 1 := by
    rw [← two_mul]; exact Nat.lt_succ_self _
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  let J := Finset.Icc (e + k + 2) (e + 2 * k + 1)
  have hJ_card : J.card = k := by
    dsimp only [J]
    rw [Nat.card_Icc]
    omega
  rw [← hJ_card]
  refine Finset.card_le_card ?_
  intro j hj
  rcases mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
  have h2_le : 2 * (r + rem) ≤ p ^ j :=
    hbound.trans (Nat.pow_le_pow_right hp.pos hj_lo)
  have hdvd_j : p ^ j ∣ x + (r + rem) := by
    have hpow_dvd : p ^ j ∣ p ^ (e + 2 * k + 1) := Nat.pow_dvd_pow p hj_hi
    have heq : x + (r + rem) = n + rem := by omega
    rw [heq]
    exact hpow_dvd.trans hdvd_top
  obtain ⟨c, hc⟩ := hdvd_j
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    omega
  have hx_eq : x = (p ^ j - (r + rem)) + p ^ j * (c - 1) := by
    have hmul : p ^ j * (c - 1) + p ^ j = p ^ j * c := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hx_mod : x % p ^ j = p ^ j - (r + rem) := by
    conv_lhs => rw [hx_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcarry : p ^ j ≤ 2 * (x % p ^ j) := by omega
  have hj_lt_log : j < Nat.log p (2 * x) + 1 := by
    have hle2x : p ^ j ≤ 2 * x := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x (p ^ j)))
    have hlog_ge : j ≤ Nat.log p (2 * x) := Nat.le_log_of_pow_le hp.one_lt hle2x
    omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hj_lt_log⟩, by omega⟩

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro L M a d
  dsimp only
  intro hpi hd hprog
  have hML_pos : 0 < M / L := Nat.zero_lt_of_lt hpi
  have hL_pos : 0 < L := by
    by_contra h
    have h0 : L = 0 := by omega
    rw [h0, Nat.div_zero] at hML_pos
    omega
  have hM2 : 2 ≤ M := by
    by_contra h
    have hM1 : M ≤ 1 := by omega
    have hpc : (2 * M).primeCounting ≥ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp
      · have : M = 1 := by omega
        subst this
        decide
    have : M / L ≤ M := Nat.div_le_self M L
    omega
  -- Step 1: Choose i < Q via CRT
  let S := Nat.primesLE (M - 1)
  let m : ℕ → ℕ := fun p => p ^ (2 * Nat.log p (M - 1) + 1)
  have hm_pos : ∀ p ∈ S, 0 < m p := by
    intro p hpS
    have hp : p.Prime := (Nat.mem_primesBelow.mp hpS).2
    exact pow_pos hp.pos _
  have hcop : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime (m p) (m q)) := by
    intro p hpS q hqS hpq
    have hp : p.Prime := (Nat.mem_primesBelow.mp hpS).2
    have hq : q.Prime := (Nat.mem_primesBelow.mp hqS).2
    exact ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hex_r : ∀ p : ℕ, ∃ r : ℕ, p ∈ S →
      a / p ^ (d.factorization p) + (d / p ^ (d.factorization p)) * r ≡ m p - 1 [MOD m p] := by
    intro p
    by_cases hpS : p ∈ S
    · have hp : p.Prime := (Nat.mem_primesBelow.mp hpS).2
      have hmp : 0 < m p := hm_pos p hpS
      haveI : NeZero (m p) := ⟨hmp.ne'⟩
      have hndvd : ¬ p ∣ d / p ^ (d.factorization p) :=
        Nat.not_dvd_ordCompl hp hd.ne'
      have hcop_d : Nat.Coprime (d / p ^ (d.factorization p)) (m p) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
      have hunit : IsUnit ((d / p ^ (d.factorization p) : ℕ) : ZMod (m p)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcop_d
      let w := hunit.unit
      have hw : (w : ZMod (m p)) = ((d / p ^ (d.factorization p) : ℕ) : ZMod (m p)) := hunit.unit_spec
      let winv : ZMod (m p) := ((w⁻¹ : (ZMod (m p))ˣ) : ZMod (m p))
      let u : ZMod (m p) :=
        winv * (((m p - 1 : ℕ) : ZMod (m p)) - ((a / p ^ (d.factorization p) : ℕ) : ZMod (m p)))
      refine ⟨u.val, fun _ => ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp only [u]
      have hinv : ((d / p ^ (d.factorization p) : ℕ) : ZMod (m p)) * winv = 1 := by
        rw [← hw]
        exact Units.mul_inv w
      calc ((a / p ^ (d.factorization p) : ℕ) : ZMod (m p)) +
              ((d / p ^ (d.factorization p) : ℕ) : ZMod (m p)) *
                (winv * (((m p - 1 : ℕ) : ZMod (m p)) -
                  ((a / p ^ (d.factorization p) : ℕ) : ZMod (m p))))
          = ((a / p ^ (d.factorization p) : ℕ) : ZMod (m p)) +
              (((d / p ^ (d.factorization p) : ℕ) : ZMod (m p)) * winv) *
                (((m p - 1 : ℕ) : ZMod (m p)) - ((a / p ^ (d.factorization p) : ℕ) : ZMod (m p))) := by ring
        _ = ((m p - 1 : ℕ) : ZMod (m p)) := by rw [hinv]; ring
    · exact ⟨0, fun h => absurd h hpS⟩
  choose r hr using hex_r
  obtain ⟨i, hiQ, hi_mod⟩ := exists_crt S m r hm_pos hcop
  obtain ⟨hMn, hdesc⟩ := hprog i hiQ
  let n := a + d * i
  have hn_mod : ∀ p ∈ S, (n / p ^ (d.factorization p)) % m p = m p - 1 := by
    intro p hpS
    have hp : p.Prime := (Nat.mem_primesBelow.mp hpS).2
    have hpe_pos : 0 < p ^ (d.factorization p) := pow_pos hp.pos _
    have hd_eq : d = p ^ (d.factorization p) * (d / p ^ (d.factorization p)) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
    have hndiv : n / p ^ (d.factorization p) =
        a / p ^ (d.factorization p) + (d / p ^ (d.factorization p)) * i := by
      have hn_eq : n = a + p ^ (d.factorization p) * ((d / p ^ (d.factorization p)) * i) := by
        dsimp only [n]
        rw [← mul_assoc, ← hd_eq]
      rw [hn_eq]
      exact Nat.add_mul_div_left a _ hpe_pos
    have hme : n / p ^ (d.factorization p) ≡ m p - 1 [MOD m p] := by
      rw [hndiv]
      have h1 : a / p ^ (d.factorization p) + (d / p ^ (d.factorization p)) * i ≡
          a / p ^ (d.factorization p) + (d / p ^ (d.factorization p)) * r p [MOD m p] :=
        Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (hi_mod p hpS))
      exact h1.trans (hr p hpS)
    have hlt : m p - 1 < m p := Nat.sub_lt (hm_pos p hpS) Nat.one_pos
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hme
  -- Step 2: Bad set of size ≤ (2 * M).primeCounting < M / L
  let qbad : ℕ → ℕ := fun p => if p < M then p ^ (Nat.log p (M - 1) + 1) else p
  let B : ℕ → Finset ℕ := fun p => (Finset.Ioc (n - M) n).filter (fun x => qbad p ∣ x)
  let bad := (Nat.primesLE (2 * M)).biUnion B
  have hB_card : ∀ p ∈ Nat.primesLE (2 * M), (B p).card ≤ 1 := by
    intro p hp2M
    have hp : p.Prime := (Nat.mem_primesBelow.mp hp2M).2
    have hq_ge : M ≤ qbad p := by
      dsimp only [qbad]
      split_ifs with hlt
      · have hlt_pow : M - 1 < p ^ (Nat.log p (M - 1) + 1) :=
          Nat.lt_pow_succ_log_self hp.one_lt (M - 1)
        omega
      · omega
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    rcases mem_filter.mp hx with ⟨hxI, hdx⟩
    rcases mem_filter.mp hy with ⟨hyI, hdy⟩
    rcases mem_Ioc.mp hxI with ⟨hx1, hx2⟩
    rcases mem_Ioc.mp hyI with ⟨hy1, hy2⟩
    rcases le_total x y with hxy | hyx
    · have hsub : qbad p ∣ y - x := Nat.dvd_sub hdy hdx
      have hlt : y - x < qbad p := by omega
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
      omega
    · have hsub : qbad p ∣ x - y := Nat.dvd_sub hdx hdy
      have hlt : x - y < qbad p := by omega
      have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
      omega
  have hbad_lt : bad.card < M / L := by
    calc bad.card
        ≤ ∑ p ∈ Nat.primesLE (2 * M), (B p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Nat.primesLE (2 * M), 1 := Finset.sum_le_sum hB_card
      _ = (Nat.primesLE (2 * M)).card := by simp
      _ = (2 * M).primeCounting := Nat.primesLE_card_eq_primeCounting (2 * M)
      _ < M / L := hpi
  -- Step 3: Pigeonhole across M / L disjoint blocks of length L
  have hex_block : ∃ b < M / L, ∀ j < L, n - M + b * L + j + 1 ∉ bad := by
    by_contra hall
    push_neg at hall
    choose fj hfj_lt hfj_bad using hall
    let f : ℕ → ℕ := fun b => if hb : b < M / L then n - M + b * L + fj b hb + 1 else 0
    have hinj : Set.InjOn f (range (M / L) : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ < M / L := mem_range.mp hb₁
      have h2 : b₂ < M / L := mem_range.mp hb₂
      dsimp only [f] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have hfj1 := hfj_lt b₁ h1
      have hfj2 := hfj_lt b₂ h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (b₁ + 1) * L ≤ b₂ * L := Nat.mul_le_mul_right L hlt
        have : (b₁ + 1) * L = b₁ * L + L := by ring
        omega
      · have hle : (b₂ + 1) * L ≤ b₁ * L := Nat.mul_le_mul_right L hgt
        have : (b₂ + 1) * L = b₂ * L + L := by ring
        omega
    have himg : (range (M / L)).image f ⊆ bad := by
      intro x hx
      rcases mem_image.mp hx with ⟨b, hb, rfl⟩
      have hb' : b < M / L := mem_range.mp hb
      dsimp only [f]
      rw [dif_pos hb']
      exact hfj_bad b hb'
    have hle : M / L ≤ bad.card := by
      calc M / L = (range (M / L)).card := (Finset.card_range _).symm
        _ = ((range (M / L)).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ bad.card := Finset.card_le_card himg
    omega
  obtain ⟨b, hb_lt, hb_clean⟩ := hex_block
  let v := n - M + b * L
  have hv_hi : v + L ≤ n := by
    have h1 : (b + 1) * L ≤ (M / L) * L := Nat.mul_le_mul_right L hb_lt
    have h2 : (M / L) * L ≤ M := Nat.div_mul_le_self M L
    have h3 : (b + 1) * L = b * L + L := by ring
    dsimp only [v]
    omega
  refine ⟨i, hiQ, v, by dsimp only [v]; omega, hv_hi, ?_⟩
  intro j hj
  let x := v + j + 1
  have hx_lo : n - M < x := by dsimp only [x, v]; omega
  have hx_hi : x ≤ n := by dsimp only [x]; omega
  have hx_pos : 0 < x := by omega
  have hx_not_bad : x ∉ bad := hb_clean j hj
  refine (Nat.factorization_le_iff_dvd hx_pos.ne' (Nat.centralBinom_ne_zero x)).mp ?_
  intro p
  by_cases hpx : p.Prime ∧ p ∣ x
  · rcases hpx with ⟨hp, hpdvd⟩
    by_cases hpM : p < M
    · have hpS : p ∈ S := Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
      have hp2M : p ∈ Nat.primesLE (2 * M) := Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
      have hnot_q : ¬ p ^ (Nat.log p (M - 1) + 1) ∣ x := by
        intro hdvd_q
        apply hx_not_bad
        refine mem_biUnion.mpr ⟨p, hp2M, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx_lo, hx_hi⟩, ?_⟩⟩
        dsimp only [qbad]
        rwa [if_pos hpM]
      have hfac_le : x.factorization p ≤ Nat.log p (M - 1) := by
        by_contra hgt
        have hge : Nat.log p (M - 1) + 1 ≤ x.factorization p := by omega
        exact hnot_q ((hp.pow_dvd_iff_le_factorization hx_pos.ne').mpr hge)
      exact hfac_le.trans (carry_count_ge_of_small_prime hp rfl hM2 hx_lo hx_hi hx_pos (hn_mod p hpS))
    · by_cases hp2M : p ≤ 2 * M
      · exfalso
        apply hx_not_bad
        have hmem2M : p ∈ Nat.primesLE (2 * M) := Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
        refine mem_biUnion.mpr ⟨p, hmem2M, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx_lo, hx_hi⟩, ?_⟩⟩
        dsimp only [qbad]
        rwa [if_neg hpM]
      · -- Large prime p > 2 * M: carries pass from n to x
        have hxdvd_cb : x ∣ n.centralBinom := (dvd_descFactorial_of_mem hx_lo hx_hi).trans hdesc
        have hfac_le_n : x.factorization p ≤ n.centralBinom.factorization p :=
          (Nat.factorization_le_iff_dvd hx_pos.ne' (Nat.centralBinom_ne_zero n)).mpr hxdvd_cb p
        have hlog_n : Nat.log p (n + n) < Nat.log p (2 * n) + 1 := by
          rw [← two_mul]; exact Nat.lt_succ_self _
        have hlog_x : Nat.log p (x + x) < Nat.log p (2 * x) + 1 := by
          rw [← two_mul]; exact Nat.lt_succ_self _
        have hcb_le : n.centralBinom.factorization p ≤ x.centralBinom.factorization p := by
          rw [Nat.centralBinom_eq_two_mul_choose n, two_mul n, Nat.factorization_choose' hp hlog_n]
          rw [Nat.centralBinom_eq_two_mul_choose x, two_mul x, Nat.factorization_choose' hp hlog_x]
          refine Finset.card_le_card ?_
          intro s hs
          rcases mem_filter.mp hs with ⟨hsIco, hscarry⟩
          have hs1 : 1 ≤ s := (mem_Ico.mp hsIco).1
          have hps_pos : 0 < p ^ s := pow_pos hp.pos s
          have hp_ps : p ∣ p ^ s := dvd_pow_self p (by omega : s ≠ 0)
          have hpxm : p ∣ x % p ^ s := (Nat.dvd_mod_iff hp_ps).mpr hpdvd
          obtain ⟨u, hu⟩ := hpxm
          have hps_eq : p ^ s = p * p ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          have hxmod_lt : x % p ^ s < p ^ s := Nat.mod_lt x hps_pos
          have hu_lt : u < p ^ (s - 1) := by
            rw [hu, hps_eq] at hxmod_lt
            exact Nat.lt_of_mul_lt_mul_left hxmod_lt
          let r := n - x
          have hr_lt : r < M := by omega
          have hnowrap : x % p ^ s + r < p ^ s := by
            have h1 : p * (u + 1) ≤ p * p ^ (s - 1) := Nat.mul_le_mul_left p hu_lt
            have h2 : p * (u + 1) = p * u + p := by ring
            omega
          have hn_mod_s : n % p ^ s = x % p ^ s + r := by
            have hxr : x + r = n := by omega
            have hrm : r % p ^ s = r := Nat.mod_eq_of_lt (by omega)
            rw [← hxr, Nat.add_mod_of_add_mod_lt (by rw [hrm]; exact hnowrap), hrm]
          have hx_carry : p ^ s ≤ 2 * (x % p ^ s) := by
            by_contra hlt
            have h2u_lt : 2 * u < p ^ (s - 1) := by
              have h1 : p * (2 * u) < p * p ^ (s - 1) := by
                have h2 : p * (2 * u) = 2 * (p * u) := by ring
                omega
              exact Nat.lt_of_mul_lt_mul_left h1
            have h2u1 : p * (2 * u + 1) ≤ p * p ^ (s - 1) := Nat.mul_le_mul_left p h2u_lt
            have h2u_eq : p * (2 * u + 1) = 2 * (p * u) + p := by ring
            rw [hn_mod_s] at hscarry
            omega
          have hs_lt_logx : s < Nat.log p (2 * x) + 1 := by
            have hle2x : p ^ s ≤ 2 * x := hx_carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x (p ^ s)))
            have := Nat.le_log_of_pow_le hp.one_lt hle2x
            omega
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hs1, hs_lt_logx⟩, by omega⟩
        exact hfac_le_n.trans hcb_le
  · have h0 : x.factorization p = 0 := by
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hpx ⟨hp, h⟩)
      · exact Nat.factorization_eq_zero_of_not_prime x hp
    rw [h0]
    exact Nat.zero_le _

end OMA.Proof_Erdos396_Up75047_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  OMA.Proof_Erdos396_Up75047_H1.solution_aux
