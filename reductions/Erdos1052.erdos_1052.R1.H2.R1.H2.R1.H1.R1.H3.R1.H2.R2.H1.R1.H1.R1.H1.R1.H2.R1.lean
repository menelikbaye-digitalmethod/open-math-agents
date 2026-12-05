import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-!
The binary component at exponent 1168 leaves room for at most one more repeated
prime outside four fixed seeds. H1 states the resulting restriction on two coprime
divisors of the unitary sum. The numerical factors below were located with FactorDB.
Their residue, divisibility and coprimality are checked by the kernel.
The binary seed W comes from the Cunningham tables (2+, exponent 1168) and
the merged H3.R2.H1.R2.H1.R2 reduction on the other 73-divisor branch.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    5 ∣ n → 19 ∣ n → 4673 ∈ S → 65537 ∈ S → 2^1168+1 ∣ 2*n →
    ∀ C D : ℕ, C % 3 = 2 → D % 3 = 2 → C.Coprime D →
      (2*5*4673*65537*789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993).Coprime (C*D) →
      C ∣ 2*n → D ∣ 2*n → False

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    4673 ∈ S → 4673 ∣ 2 ^ padicValNat 2 n + 1 → 73 ∣ padicValNat 2 n →
    (∀ d ∈ ({96, 128, 192, 224} : Finset ℕ),
      n.factorization 4673 % (2 * d) ≠ d) →
    512 ∣ n.factorization 4673 →
    128 ∣ n.factorization 65537 →
    n.factorization 65537 % 512 ≠ 256 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro obstruct tail
  obtain ⟨A, tail⟩ := tail
  refine ⟨A, ?_⟩
  intro n hn hns S hs hbig budget h4 h3 h5 h7 h19 ext h16 h64 h31 low h607 h223 no3967 h48 prod szlo szhi phase h65537 no3 no7 h80 s4673 root d73 table div32
  have dtwo : 2 ∣ n := by
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def n Nat.prime_two]
    clear * - h80; omega
  have src := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.ufac hn Nat.prime_two dtwo
  rw [Nat.factorization_def n Nat.prime_two] at src
  obtain ⟨w,hw⟩ := (show Nat.Coprime 16 73 by decide).mul_dvd_of_dvd_of_dvd h16 d73
  change padicValNat 2 n=1168*w at hw
  have oddw : Odd w := by
    by_contra he
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp he
    clear * - hk hw phase; omega
  have Adiv : 2^1168+1 ∣ 2*n := by
    apply dvd_trans _ src
    rw [hw,pow_mul]
    simpa using oddw.nat_add_dvd_pow_add_pow ((2:ℕ)^1168) 1
  have sF := (hs 65537).mpr ⟨by norm_num,by decide,h65537⟩
  have unit {z : ℕ} (m : z ∈ S) : z^n.factorization z + 1 ∣ 2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.ufac hn ((hs _).mp m).1
    ((dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hs _).mp m).2.2)
  have exLayer {z d C D : ℕ} (m : z ∈ S) (hc : C%3=2) (hd : D%3=2)
      (cop : C.Coprime D) (sep : (2*5*4673*65537*789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993).Coprime (C*D))
      (dc : C ∣ z^d+1) (dd : D ∣ z^d+1) : n.factorization z % (2*d) ≠ d := by
    intro h
    have db := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.layer (z:=z) h).trans (unit m)
    exact obstruct n S hn hs hbig budget h5 h19 s4673 sF Adiv C D hc hd cop sep (dc.trans db) (dd.trans db)
  have x4673_32 := exLayer (d:=32) (C:=4041303922235402719268156033) (D:=489213086041413707367277106829504068609) s4673 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x4673_64 := exLayer (d:=64) (C:=3822424772535635966993140481) (D:=934891137649870584737151493738819734346869976819692326455070934965656994882042225123272554684069521605800132280911039364769123363724967779594113057788952143271514737032610745062694112385516579529742878096641) s4673 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x4673_256 := exLayer (d:=256) (C:=1759535387760641) (D:=40164368086781397374218241) s4673 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x65537_16 := exLayer (d:=16) (C:=4365089) (D:=7941317009635833532183463618657) sF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x65537_256 := exLayer (d:=256) (C:=2478250459649) (D:=9113387193240421672340993) sF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f128 := table 128 (by decide)
  have cut : 512 ∣ n.factorization 4673 := by
    have d64 : 64 ∣ n.factorization 4673 := by clear * - div32 x4673_32; omega
    have d128 : 128 ∣ n.factorization 4673 := by clear * - d64 x4673_64; omega
    have d256 : 256 ∣ n.factorization 4673 := by clear * - d128 f128; omega
    clear * - d256 x4673_256
    omega
  have small {d c : ℕ} (pc : c.Prime) (lt : c < 2100)
      (bad : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
      (dv : c ∣ 65537^d+1) : n.factorization 65537 % (2*d) ≠ d := by
    intro h
    have two := dv.trans ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.layer (z:=65537) h).trans (unit sF))
    have dn := ((Nat.coprime_primes pc Nat.prime_two).mpr bad.1).dvd_of_dvd_mul_left two
    have hit := low c pc dn lt
    clear * - hit bad
    tauto
  have y1 := small (d:=1) (c:=11) (by norm_num) (by decide) (by decide) (by decide)
  have y4 := small (d:=4) (c:=17) (by norm_num) (by decide) (by decide) (by decide)
  have y8 := small (d:=8) (c:=257) (by norm_num) (by decide) (by decide) (by decide)
  have y32 := small (d:=32) (c:=1409) (by norm_num) (by decide) (by decide) (by decide)
  have y64 := small (d:=64) (c:=641) (by norm_num) (by decide) (by decide) (by decide)
  have y2 : n.factorization 65537 % 4 ≠ 2 := by
    intro ph
    have p5 : 5 ∣ 65537^n.factorization 65537+1 :=
      (show 5 ∣ 65537^2+1 by decide).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.layer (z:=65537) (d:=2) ph)
    have n19 := (hs 19).not.mp (show 19 ∉ S by intro h; have b := (hbig 19 h).1; exact (by decide : ¬128≤19) b)
    have no19 : ¬ 19^2 ∣ n := fun h => n19 ⟨by decide,by decide,h⟩
    have hp : Nat.Prime 19 := by decide
    rw [hp.pow_dvd_iff_le_factorization hn.2.ne'] at no19
    have pos := hp.factorization_pos_of_dvd hn.2.ne' h19
    have e19 : n.factorization 19 = 1 := by clear * - pos no19; omega
    have inc : ({65537,19} : Finset ℕ) ⊆ n.primeFactors := by
      intro p h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨by norm_num,(dvd_pow_self 65537 (by decide : 2≠0)).trans h65537,hn.2.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp,h19,hn.2.ne'⟩
    have dv := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z^n.factorization z) inc
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at dv
    simp [e19,show (65537:ℕ) ≠ 19 by decide] at dv
    rw [add_comm] at p5
    have sq : 5^2 ∣ 2*n := (show 5*5 ∣ (1+65537^n.factorization 65537)*20 from Nat.mul_dvd_mul p5 (by decide)).trans dv
    have mem := (hs 5).mpr ⟨by decide,by decide,(show (5^2).Coprime 2 by decide).dvd_of_dvd_mul_left sq⟩
    exact (by decide : ¬128≤5) (hbig 5 mem).1
  have fcut : 128 ∣ n.factorization 65537 := by
    have e2 : 2 ∣ n.factorization 65537 := by clear * - y1; omega
    have e4 : 4 ∣ n.factorization 65537 := by clear * - e2 y2; omega
    have e8 : 8 ∣ n.factorization 65537 := by clear * - e4 y4; omega
    have e16 : 16 ∣ n.factorization 65537 := by clear * - e8 y8; omega
    have e32 : 32 ∣ n.factorization 65537 := by clear * - e16 x65537_16; omega
    have e64 : 64 ∣ n.factorization 65537 := by clear * - e32 y32; omega
    clear * - e64 y64
    omega
  exact tail n hn hns S hs hbig budget h4 h3 h5 h7 h19 ext h16 h64 h31 low h607 h223 no3967 h48 prod szlo szhi phase h65537 no3 no7 h80 s4673 root d73 table cut fcut x65537_256

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
