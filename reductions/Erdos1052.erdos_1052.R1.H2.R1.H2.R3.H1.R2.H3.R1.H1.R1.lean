import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1

/-! Parity of the exceptional root multiplicity separates a cubic Wieferich root from a pair of repeated roots and forces a further source in both cases. -/

/- The simple-seed case and abundance estimates are from adammcarter's Graham extension.
We apply its argument to every mod-three root individually. The order lemma is due to Narden91. -/
namespace FermatParity1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem simple_seed_impossible {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 0)
    (p0 : ℕ) (hp0 : p0.Prime) (hp0d : p0 ∣ 2^m+1) (hp03 : p0%3=2) (hp0z : p0 ∉ N) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨k, rfl⟩ : ∃ k, m = k * 4 := ⟨m / 4, by omega⟩
  have hx : 2 ^ (k * 4) + 1 = (2 ^ k) ^ 4 + 1 := by rw [pow_mul]
  have hp02 : p0 ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hp0d
    omega
  have hp0P : p0 ∈ P := S5 p0 hp0 hp02 hp0z hp0d
  have h3d : 3 ∣ p0 + 1 := by omega
  have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p0 hp0P h3d
  have hp029 : 29 ≤ p0 := by
    by_contra hlt
    have hlt' : p0 < 29 := by omega
    have h2le := hp0.two_le
    rw [hx] at hp0d
    interval_cases p0 <;> first
      | omega
      | (norm_num at hp0; done)
      | exact not_dvd_fourth_5 _ hp0d
      | exact not_dvd_fourth_11 _ hp0d
      | exact not_dvd_fourth_23 _ hp0d
      | exact S4b 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 17 hp0P (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + 1 / (p0 : ℚ)) else
      if p = p0 then 1 + 1 / (p0 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hp0q : (29 : ℚ) ≤ p0 := by exact_mod_cast hp029
  have hinv0 : 0 < 1 / (p0 : ℚ) := by positivity
  have hinv : 1 / (p0 : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp0q
  have hp0ne3 : p0 ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + 1 / (p0 : ℚ)) := by rw [hβ, if_pos rfl]
  have bp0 : β p0 = 1 + 1 / (p0 : ℚ) := by rw [hβ, if_neg hp0ne3, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ p0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e0 => by
    rw [hβ, if_neg e3, if_neg e0]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num) (by omega)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num) (by omega)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num) (by omega)]; norm_num
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    by_cases e0 : p = p0
    · subst e0; rw [bp0]; exact ⟨le_refl _, one_add_le_B hp0.two_le⟩
    rw [bd p e3 e0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p0 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp p0 hp0P hd h3d
      rw [b3, bp0]; norm_num
    by_cases e0 : c = p0
    · subst e0; exact absurd hd (S3 c hp0 hp02 hp0z hp0d p hp)
    exact absurd (bd c e3 e0) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith


theorem every_seed_repeated {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (hlarge : 64 ≤ padicValNat 2 n) (four : 4∣padicValNat 2 n)
    (q : ℕ) (pq : q.Prime) (qd : q∣2^(padicValNat 2 n)+1) (q3 : q%3=2) : q∈N := by
  by_contra qnot
  have hn0 : n≠0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hlarge four qd
  have hm : 10≤n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  exact simple_seed_impossible hP hN hK ⟨hK1,hK2⟩ E hm (by omega) q pq qd q3 qnot

private lemma pow_two_order_dvd_pred {z r : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    {x : ZMod z} (hx : x ^ (2 ^ r) = -1) :
    2 ^ (r + 1) ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod z) = 0 := by linear_combination -h
    have hzdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2zero)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzdvd).resolve_left hz.ne_one)
  have hxpow : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hx]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hxpow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq_top : j = r + 1 := by
    by_contra hne
    have hj_le_r : j ≤ r := by omega
    have hdvd_r : orderOf x ∣ 2 ^ r := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hj_le_r
    have hx1 : x ^ (2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
    exact hneg1 (hx.symm.trans hx1)
  have hord_eq : orderOf x = 2 ^ (r + 1) := by rw [hj_eq, hj_eq_top]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero r two_ne_zero)] at hx
    have h1 : (1 : ZMod z) = 0 := by linear_combination hx
    exact one_ne_zero h1
  let u : (ZMod z)ˣ := Units.mk0 x hx_ne
  have hu_pow : u ^ (z - 1) = 1 := by
    ext
    change x ^ (z - 1) = 1
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hu_ord_dvd : orderOf u ∣ z - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hu_ord_eq : orderOf u = orderOf x := by
    simpa [u] using (orderOf_units (y := u)).symm
  rw [hu_ord_eq, hord_eq] at hu_ord_dvd
  exact hu_ord_dvd

theorem order_dvd {z s : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hdvd : z ∣ 2 ^ (2 ^ s) + 1) : 2 * 2 ^ s ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hcast : (2 : ZMod z) ^ (2 ^ s) = -1 := by
    have h0 : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h := pow_two_order_dvd_pred hz hz2 (r := s) hcast
  rwa [pow_succ, mul_comm] at h


end FermatParity1052

/- A mod-three prime with odd multiplicity and a second, odd source for an even total valuation. -/
namespace FermatParity1052

theorem residue_prime {F : ℕ} (res : F%3=2) :
    ∃ q∈F.primeFactors, q%3=2 ∧ Odd (F.factorization q) := by
  by_contra no
  have one (p : ℕ) (hp : p∈F.primeFactors) : p^(F.factorization p)%3=1 := by
    have notzero : p%3≠0 := by
      intro h
      have v := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    by_cases e : p%3=1
    · rw [Nat.pow_mod,e]; simp
    have two : p%3=2 := by omega
    have ev := (Nat.even_or_odd (F.factorization p)).resolve_right (fun o => no ⟨p,hp,two,o⟩)
    obtain ⟨j,hj⟩ := ev
    have sq : p^2%3=1 := by rw [Nat.pow_mod,two]
    rw [hj,←two_mul,pow_mul,Nat.pow_mod,sq]; simp
  have allone (U : Finset ℕ) (sub : U⊆F.primeFactors) : (∏ p∈U,p^F.factorization p)%3=1 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,one p (sub (Finset.mem_insert_self _ _)),
        ih (fun _ hx => sub (Finset.mem_insert_of_mem hx))]
  have e := allone F.primeFactors (Finset.Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : F≠0)] at e
  omega

theorem odd_source {n q a : ℕ} (nz : n≠0) (pq : q.Prime)
    (even : Even (n.factorization q)) (odd : Odd ((2^a+1).factorization q))
    (bal : n.factorization q = (2^a+1).factorization q +
        ∑ p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) :
    ∃ p∈n.primeFactors.erase 2,p≠q ∧ Odd ((1+p^n.factorization p).factorization q) := by
  by_contra no
  have each (p : ℕ) (hp : p∈n.primeFactors.erase 2) : Even ((1+p^n.factorization p).factorization q) := by
    by_cases eq : p=q
    · subst p
      have hpP := Finset.mem_of_mem_erase hp
      have he := pq.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hpP)
      have dv : q∣q^n.factorization q := dvd_pow_self _ (by omega)
      have ne : ¬q∣1+q^n.factorization q := fun d => pq.not_dvd_one ((Nat.dvd_add_left dv).mp d)
      rw [Nat.factorization_eq_zero_of_not_dvd ne]
      exact ⟨0,rfl⟩
    · exact (Nat.even_or_odd _).resolve_right (fun o => no ⟨p,hp,eq,o⟩)
  have es : Even (∑ p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) :=
    Finset.sum_induction _ (fun v : ℕ => Even v) (fun x y hx hy => hx.add hy) ⟨0,rfl⟩ each
  obtain ⟨x,hx⟩ := even
  obtain ⟨y,hy⟩ := odd
  obtain ⟨z,hz⟩ := es
  omega

-- Generalizes the square-lifting lemma of jaredwilder, PR 53997.
lemma wieferich_from_power {q a e : ℕ} (hd : q^e ∣ 2^a+1) (ha : 2*a ∣ q-1) :
    q^e ∣ 2^(q-1)-1 := by
  obtain ⟨k,hk⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) (q^e)).mpr hd
  push_cast at hz
  have hn : (2:ZMod (q^e))^a = -1 := eq_neg_of_add_eq_zero_left hz
  have he : (2:ZMod (q^e))^(q-1) = 1 := by
    rw [hk, mul_comm 2 a, pow_mul, pow_mul, hn]
    norm_num
  have hcast : ((2^(q-1)-1:ℕ):ZMod (q^e))=0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _) : 1≤2^(q-1))]
    push_cast
    rw [he,sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast


end FermatParity1052
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1
open FermatParity1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_adic_le_nine_of_sparse_nonsimple)

/-- An odd seed valuation requires a cubic Wieferich divisor and an odd contribution from another prime. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      z^2 ∣ 2^padicValNat 2 n+1 ∧ z^2 ∣ 2^(z-1)-1 ∧
      Odd ((2^padicValNat 2 n+1).factorization z) ∧ z^3 ∣ 2^padicValNat 2 n+1 ∧ z^3 ∣ 2^(z-1)-1 ∧
      (∃ p ∈ n.primeFactors.erase 2, p≠z ∧ Odd ((1+p^n.factorization p).factorization z))) → padicValNat 2 n ≤ A₁

/-- An even seed valuation requires two distinct repeated primes in the Fermat seed and an odd contribution to the second. -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      z^2 ∣ 2^padicValNat 2 n+1 ∧ z^2 ∣ 2^(z-1)-1 ∧
      Even ((2^padicValNat 2 n+1).factorization z) ∧
      (∃ q ∈ S, q≠z ∧ q.Prime ∧ q%24=17 ∧ 2*padicValNat 2 n∣q-1 ∧
        z^2*q ∣ 2^padicValNat 2 n+1 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧
        Even (n.factorization q) ∧
        ∃ p ∈ n.primeFactors.erase 2, p≠q ∧ Odd ((1+p^n.factorization p).factorization q))) → padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1.H1 := by
  rintro ⟨A,fa⟩ ⟨B,fb⟩
  refine ⟨max A B,?_⟩
  intro n up ns S spec floor budget a4 four pure h3 twoSum large lower seed
  obtain ⟨z,hz,pz,z137,z24,zF,zord,zev,zv2,zlow,zbal,zsq,zw⟩ := seed
  let a := padicValNat 2 n
  let F := 2^a+1
  have Fpos : 0<F := Nat.succ_pos _
  by_cases zo : Odd (F.factorization z)
  · have z2 := (pz.pow_dvd_iff_le_factorization Fpos.ne').mp zsq
    have z3 : z^3 ∣ F := (pz.pow_dvd_iff_le_factorization Fpos.ne').mpr (by
      obtain ⟨j,hj⟩ := zo
      omega)
    have inc := odd_source up.2.ne' pz zev zo zbal
    exact (fa n up ns S spec floor budget a4 four pure h3 twoSum large lower
      ⟨z,hz,pz,z137,z24,zF,zord,zev,zv2,zlow,zbal,zsq,zw,zo,z3,wieferich_from_power z3 zord,inc⟩).trans (le_max_left _ _)
  · have zEven := (Nat.even_or_odd (F.factorization z)).resolve_right zo
    have F3 : F%3=2 := by
      obtain ⟨j,hj⟩ := four
      dsimp [F,a]
      rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨q,qF,q3,qodd⟩ := residue_prime F3
    have pq := Nat.prime_of_mem_primeFactors qF
    have qd := Nat.dvd_of_mem_primeFactors qF
    have ne : q≠z := fun e => zo (e ▸ qodd)
    have hN : ∀ t∈S,t.Prime ∧ 128≤t ∧ S.card+3≤t :=
      fun t ht => ⟨((spec t).mp ht).1,floor t ht⟩
    have simple : ∀ r∈n.primeFactors, r≠2 → r∉S → n.factorization r=1 := by
      intro r hr n2 nS
      have pr := Nat.prime_of_mem_primeFactors hr
      exact LTS1052S4E.force_simple up pr (Nat.dvd_of_mem_primeFactors hr)
        (fun sq => nS ((spec r).mpr ⟨pr,n2,sq⟩))
    have qr := every_seed_repeated up hN budget simple large four q pq qd q3
    have qe := (Nat.even_or_odd (n.factorization q)).resolve_right (fun odd => by
      have small := two_adic_le_nine_of_sparse_nonsimple up hN budget simple
        (fun _ _ _ => ⟨q,qr,q3,odd⟩)
      omega)
    have q2 := ((spec q).mp qr).2.1
    have an : 2 ∣ n := Nat.dvd_of_factorization_pos (by
      rw [Nat.factorization_def n Nat.prime_two]; omega)
    have qbal := LTS1052S4E.source_budget up an pq q2
    have inc := odd_source up.2.ne' pq qe qodd qbal
    have pure' : a=2^(a.factorization 2) := by
      have e := Nat.ordProj_mul_ordCompl_eq_self a 2
      change 2^(a.factorization 2)*ordCompl[2] a=a at e
      rw [show ordCompl[2] a=1 from pure,mul_one] at e
      exact e.symm
    have qo : 2*a ∣ q-1 := by
      change q ∣ 2^a+1 at qd
      rw [pure'] at qd ⊢
      exact order_dvd pq q2 qd
    have q24 : q%24=17 := by
      obtain ⟨t,ht⟩ := (show 4∣a from four)
      obtain ⟨c,hc⟩ := qo
      have e : q-1=8*(t*c) := by rw [hc,ht]; ring
      have := pq.two_le
      omega
    have cop : Nat.Coprime q z := pq.coprime_iff_not_dvd.mpr
      (fun dv => ne ((Nat.prime_dvd_prime_iff_eq pq pz).mp dv))
    have both : z^2*q∣F := (cop.symm.pow_left 2).mul_dvd_of_dvd_of_dvd zsq qd
    exact (fb n up ns S spec floor budget a4 four pure h3 twoSum large lower
      ⟨z,hz,pz,z137,z24,zF,zord,zev,zv2,zlow,zbal,zsq,zw,zEven,q,qr,ne,pq,q24,qo,both,qodd,qe,inc⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1
