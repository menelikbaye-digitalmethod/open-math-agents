import OMAStatements.S_oeis_a053029
import Mathlib

namespace OMA.P_oeis_a053029

open OMA.S_oeis_a053029

/-- Fibonacci Q-matrix over `ℤ`. -/
private def fibMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

private lemma fibMat_pow (n : ℕ) :
    fibMat ^ (n + 1) = !![(Nat.fib (n + 2) : ℤ), (Nat.fib (n + 1) : ℤ);
                          (Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ)] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [fibMat]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

private lemma fib_add_mul (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib (a + 1) * Nat.fib (b + 1) + Nat.fib a * Nat.fib b := by
  have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) (pow_add fibMat (a + 1) (b + 1))
  rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, fibMat_pow, fibMat_pow, fibMat_pow] at h11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11
  exact_mod_cast h11

/-- Cassini's identity: `F(n + 1) * F(n - 1) - F(n)^2 = (-1)^n`, and in particular
`F(n + 1)^2 - F(n) * F(n + 2) = (-1)^n`. -/
private lemma cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) = (-1 : ℤ) ^ n := by
  have hdet : (fibMat ^ (n + 1)).det = (-1 : ℤ) ^ (n + 1) := by
    rw [Matrix.det_pow]
    have hd : fibMat.det = -1 := by simp [fibMat, Matrix.det_fin_two]
    rw [hd]
  rw [fibMat_pow, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdet
  have h1 : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = -((-1 : ℤ) ^ n) := by
    rw [pow_succ'] at hdet; linarith
  linarith

/-- Existence of a positive Pisano period via pigeonhole on `(F k % m, F (k+1) % m)`. -/
private lemma exists_pisanoPeriod (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, IsPisanoPeriod m p := by
  let f : Fin (m * m + 1) → Fin m × Fin m := fun k =>
    (⟨Nat.fib k.val % m, Nat.mod_lt _ (by omega)⟩,
     ⟨Nat.fib (k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m * m + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by have := Fin.val_ne_of_ne hne; omega)
  have hmod0 : Nat.fib i.val % m = Nat.fib j.val % m := congr_arg (fun p => p.1.val) heq
  have hmod1 : Nat.fib (i.val + 1) % m = Nat.fib (j.val + 1) % m := congr_arg (fun p => p.2.val) heq
  -- Backward induction on `i` shows `F(j - i) % m = F 0 % m = 0` and `F(j - i + 1) % m = F 1 % m = 1 % m`!
  have hback : ∀ a b : ℕ, a ≤ b →
      Nat.fib a % m = Nat.fib b % m →
      Nat.fib (a + 1) % m = Nat.fib (b + 1) % m →
      Nat.fib (b - a) % m = 0 ∧ Nat.fib (b - a + 1) % m = 1 % m := by
    intro a
    induction a with
    | zero =>
      intro b _ h0 h1
      simpa using And.intro h0.symm h1.symm
    | succ a ih =>
      intro b hab h0 h1
      have hb : 1 ≤ b := by omega
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', rfl⟩
      have hprev : Nat.fib a % m = Nat.fib b' % m := by
        have ha2 : Nat.fib (a + 2) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
        have hb2 : Nat.fib (b' + 2) = Nat.fib b' + Nat.fib (b' + 1) := Nat.fib_add_two
        have hstep : (Nat.fib a + Nat.fib (a + 1)) % m = (Nat.fib b' + Nat.fib (b' + 1)) % m := by
          rw [← ha2, ← hb2]; exact h1
        have h1' : (Nat.fib a % m + Nat.fib (a + 1) % m) % m =
            (Nat.fib b' % m + Nat.fib (b' + 1) % m) % m := by
          simpa [Nat.add_mod] using hstep
        rw [h0] at h1'
        have hlt1 : Nat.fib a % m < m := Nat.mod_lt _ (by omega)
        have hlt2 : Nat.fib b' % m < m := Nat.mod_lt _ (by omega)
        have hlt3 : Nat.fib (b' + 1) % m < m := Nat.mod_lt _ (by omega)
        by_contra hne_ab
        have hd : ((Nat.fib a % m : ℤ) - (Nat.fib b' % m : ℤ)) % (m : ℤ) = 0 := by
          have hz : ((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) % (m : ℤ) =
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) % (m : ℤ) := by
            exact_mod_cast h1'
          have hsub : (((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) -
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ)) % (m : ℤ) = 0 := by
            rw [Int.sub_emod, hz, sub_self, Int.zero_emod]
          have hsimp : ((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) -
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) =
              (Nat.fib a % m : ℤ) - (Nat.fib b' % m : ℤ) := by push_cast; ring
          rwa [hsimp] at hsub
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hd
        have hlt1z : (Nat.fib a : ℤ) % (m : ℤ) < (m : ℤ) := by
          rw [← Int.natCast_emod]; exact_mod_cast hlt1
        have hlt2z : (Nat.fib b' : ℤ) % (m : ℤ) < (m : ℤ) := by
          rw [← Int.natCast_emod]; exact_mod_cast hlt2
        have h01 : (0 : ℤ) ≤ (Nat.fib a : ℤ) % (m : ℤ) := by
          rw [← Int.natCast_emod]; positivity
        have h02 : (0 : ℤ) ≤ (Nat.fib b' : ℤ) % (m : ℤ) := by
          rw [← Int.natCast_emod]; positivity
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        have heq_z : ((Nat.fib a % m : ℕ) : ℤ) = ((Nat.fib b' % m : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod]; linarith
        exact hne_ab (by exact_mod_cast heq_z)
      have hres := ih b' (by omega) hprev h0
      simpa [Nat.succ_sub_succ] using hres
  obtain ⟨h0, h1⟩ := hback i.val j.val (le_of_lt hlt) hmod0 hmod1
  exact ⟨j.val - i.val, by omega, h0, h1⟩

private lemma pisanoPeriod_spec (m : ℕ) (hm : 1 ≤ m) :
    IsPisanoPeriod m (pisanoPeriod m) :=
  Nat.sInf_mem (exists_pisanoPeriod m hm)

private lemma pisanoPeriod_le (m p : ℕ) (hp : IsPisanoPeriod m p) :
    pisanoPeriod m ≤ p :=
  Nat.sInf_le hp

/-- Entry point `z(m)`: least `z ≥ 1` with `m ∣ F(z)`. -/
private noncomputable def fibEntry (m : ℕ) : ℕ :=
  sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }

private lemma exists_fibEntry (m : ℕ) (hm : 1 ≤ m) :
    ∃ z : ℕ, 0 < z ∧ m ∣ Nat.fib z := by
  obtain ⟨p, hp0, hp1, _⟩ := exists_pisanoPeriod m hm
  exact ⟨p, hp0, Nat.dvd_of_mod_eq_zero hp1⟩

private lemma fibEntry_spec (m : ℕ) (hm : 1 ≤ m) :
    0 < fibEntry m ∧ m ∣ Nat.fib (fibEntry m) :=
  Nat.sInf_mem (exists_fibEntry m hm)

private lemma dvd_fib_iff_fibEntry_dvd (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    m ∣ Nat.fib k ↔ fibEntry m ∣ k := by
  constructor
  · intro hk
    have hz := fibEntry_spec m hm
    have hgcd : m ∣ Nat.fib (Nat.gcd k (fibEntry m)) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hk hz.2
    have hpos : 0 < Nat.gcd k (fibEntry m) := Nat.gcd_pos_of_pos_right k hz.1
    have hle : fibEntry m ≤ Nat.gcd k (fibEntry m) :=
      Nat.sInf_le ⟨hpos, hgcd⟩
    have hge : Nat.gcd k (fibEntry m) ≤ fibEntry m :=
      Nat.gcd_le_right k hz.1
    have heq : Nat.gcd k (fibEntry m) = fibEntry m := le_antisymm hge hle
    rw [← heq]
    exact Nat.gcd_dvd_left k (fibEntry m)
  · intro hk
    exact dvd_trans (fibEntry_spec m hm).2 (Nat.fib_dvd _ _ hk)

/-- For multiples `j * z` where `m ∣ F(z)`, `F(j * z + 1) ≡ F(z + 1)^j (mod m)`. -/
private lemma fib_mul_succ_mod (m z : ℕ) (hz : m ∣ Nat.fib z) (j : ℕ) :
    Nat.fib (j * z + 1) % m = (Nat.fib (z + 1) ^ j) % m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hadd : (j + 1) * z + 1 = j * z + z + 1 := by ring
    rw [hadd, fib_add_mul]
    have h0 : Nat.fib z % m = 0 := Nat.mod_eq_zero_of_dvd hz
    rw [Nat.add_mod, Nat.mul_mod (Nat.fib (j * z + 1)), ih,
      Nat.mul_mod (Nat.fib (j * z)), h0, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod,
      ← Nat.mul_mod, pow_succ]

/-- `IsPisanoPeriod m p` iff `p = j * z` for some `j ≥ 1` with `F(z + 1)^j ≡ 1 (mod m)`. -/
private lemma isPisanoPeriod_iff (m : ℕ) (hm : 1 ≤ m) (p : ℕ) :
    IsPisanoPeriod m p ↔
      ∃ j : ℕ, 0 < j ∧ p = j * fibEntry m ∧ Nat.fib (fibEntry m + 1) ^ j % m = 1 % m := by
  have hz := fibEntry_spec m hm
  constructor
  · rintro ⟨hp0, hpF, hpS⟩
    have hdvd : fibEntry m ∣ p := (dvd_fib_iff_fibEntry_dvd m hm p).mp (Nat.dvd_of_mod_eq_zero hpF)
    rcases hdvd with ⟨j, rfl⟩
    have hj0 : 0 < j := by
      rcases eq_or_ne j 0 with rfl | hne
      · simp at hp0
      · omega
    refine ⟨j, hj0, by ring, ?_⟩
    rw [mul_comm] at hpS
    rwa [← fib_mul_succ_mod m (fibEntry m) hz.2 j]
  · rintro ⟨j, hj0, rfl, hpow⟩
    refine ⟨Nat.mul_pos hj0 hz.1, ?_, ?_⟩
    · exact Nat.mod_eq_zero_of_dvd ((dvd_fib_iff_fibEntry_dvd m hm (j * fibEntry m)).mpr (dvd_mul_left _ _))
    · rw [fib_mul_succ_mod m (fibEntry m) hz.2 j, hpow]

/-- Exact characterization of `fibZeros m`: it equals the minimal `j ≥ 1` such that
`F(z + 1)^j ≡ 1 (mod m)` where `z = fibEntry m`. -/
private lemma fibZeros_eq_order (m : ℕ) (hm : 1 ≤ m) :
    pisanoPeriod m = fibZeros m * fibEntry m ∧
    0 < fibZeros m ∧
    Nat.fib (fibEntry m + 1) ^ fibZeros m % m = 1 % m ∧
    ∀ j : ℕ, 0 < j → Nat.fib (fibEntry m + 1) ^ j % m = 1 % m → fibZeros m ≤ j := by
  have hz := fibEntry_spec m hm
  obtain ⟨r, hr0, hpeq, hrpow⟩ := (isPisanoPeriod_iff m hm (pisanoPeriod m)).mp (pisanoPeriod_spec m hm)
  have hrmin : ∀ j : ℕ, 0 < j → Nat.fib (fibEntry m + 1) ^ j % m = 1 % m → r ≤ j := by
    intro j hj0 hjpow
    have hper : IsPisanoPeriod m (j * fibEntry m) :=
      (isPisanoPeriod_iff m hm _).mpr ⟨j, hj0, rfl, hjpow⟩
    have hle := pisanoPeriod_le m (j * fibEntry m) hper
    rw [hpeq] at hle
    exact Nat.le_of_mul_le_mul_right hle hz.1
  have hzeros_eq : fibZeros m = r := by
    unfold fibZeros
    rw [hpeq]
    have hbij : ((Finset.range (r * fibEntry m)).filter (fun k => Nat.fib k % m = 0)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun k _ => k / fibEntry m) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact Nat.div_lt_of_lt_mul (by linarith)
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        have ha' : fibEntry m ∣ a := (dvd_fib_iff_fibEntry_dvd m hm a).mp (Nat.dvd_of_mod_eq_zero ha.2)
        have hb' : fibEntry m ∣ b := (dvd_fib_iff_fibEntry_dvd m hm b).mp (Nat.dvd_of_mod_eq_zero hb.2)
        have ha_eq := Nat.mul_div_cancel' ha'
        have hb_eq := Nat.mul_div_cancel' hb'
        rw [← ha_eq, ← hb_eq, hab]
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨j * fibEntry m, ?_, Nat.mul_div_cancel j hz.1⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith [hz.1], ?_⟩
        exact Nat.mod_eq_zero_of_dvd ((dvd_fib_iff_fibEntry_dvd m hm _).mpr (dvd_mul_left _ _))
    rw [hbij, Finset.card_range]
  rw [hzeros_eq]
  exact ⟨hpeq, hr0, hrpow, hrmin⟩

/-- Core characterization of `A053029`: for `m ≥ 1`, `fibZeros m = 4 ↔ 3 ≤ m ∧ Odd (fibEntry m)`. -/
private lemma fibZeros_eq_four_iff (m : ℕ) (hm : 1 ≤ m) :
    fibZeros m = 4 ↔ 3 ≤ m ∧ Odd (fibEntry m) := by
  have hz := fibEntry_spec m hm
  obtain ⟨_, hnu0, hpow, hmin⟩ := fibZeros_eq_order m hm
  have hcass := cassini (fibEntry m)
  have hzm : (m : ℤ) ∣ (Nat.fib (fibEntry m) : ℤ) := Int.natCast_dvd_natCast.mpr hz.2
  have hsq : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 - (-1 : ℤ) ^ fibEntry m) % (m : ℤ) = 0 := by
    have heq : (Nat.fib (fibEntry m + 1) : ℤ) ^ 2 - (-1 : ℤ) ^ fibEntry m =
        (Nat.fib (fibEntry m) : ℤ) * (Nat.fib (fibEntry m + 2) : ℤ) := by linarith
    rw [heq]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left hzm _)
  constructor
  · intro h4
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · have hle := hmin 1 (by omega) (by simp [Nat.mod_one])
        omega
      · have hz2 : fibEntry 2 = 3 := by
          have hle3 : fibEntry 2 ≤ 3 := Nat.sInf_le ⟨by omega, by decide⟩
          have hne1 : fibEntry 2 ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
          have hne2 : fibEntry 2 ≠ 2 := fun h => by rw [h] at hz; norm_num at hz
          omega
        have hle := hmin 1 (by omega) (by rw [hz2]; decide)
        omega
    refine ⟨hm3, ?_⟩
    by_contra hnotodd
    have heven : Even (fibEntry m) := Nat.not_odd_iff_even.mp hnotodd
    rw [heven.neg_one_pow] at hsq
    have hpow2 : Nat.fib (fibEntry m + 1) ^ 2 % m = 1 % m := by
      have hz2 : ((Nat.fib (fibEntry m + 1) ^ 2 : ℕ) : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
        have : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 - 1) % (m : ℤ) = 0 := hsq
        have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr this
        simpa using this
      exact_mod_cast hz2
    have hle := hmin 2 (by omega) hpow2
    omega
  · rintro ⟨hm3, hodd⟩
    rw [hodd.neg_one_pow] at hsq
    have hsq_mod : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 + 1) % (m : ℤ) = 0 := by
      simpa [sub_neg_eq_add] using hsq
    have hpow4 : Nat.fib (fibEntry m + 1) ^ 4 % m = 1 % m := by
      have hz4 : ((Nat.fib (fibEntry m + 1) ^ 4 : ℕ) : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have hfac : ((Nat.fib (fibEntry m + 1) ^ 4 : ℕ) : ℤ) - 1 =
            ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 + 1) * ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 - 1) := by
          push_cast; ring
        rw [hfac]
        exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hsq_mod) _)
      exact_mod_cast hz4
    have hle4 : fibZeros m ≤ 4 := hmin 4 (by omega) hpow4
    have hne1 : fibZeros m ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hpow
      have h1z : (Nat.fib (fibEntry m + 1) : ℤ) % (m : ℤ) = 1 % (m : ℤ) := by exact_mod_cast hpow
      have h2m : (2 : ℤ) % (m : ℤ) = 0 := by
        have : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 + 1) % (m : ℤ) = (1 ^ 2 + 1) % (m : ℤ) := by
          rw [Int.add_emod, sq, Int.mul_emod, h1z, ← Int.mul_emod, ← sq, ← Int.add_emod]
        rw [hsq_mod] at this
        norm_num at this
        exact this.symm
      have hdvd2 : (m : ℤ) ∣ 2 := Int.dvd_of_emod_eq_zero h2m
      have : (m : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
      omega
    have hne2 : fibZeros m ≠ 2 := by
      intro h2
      rw [h2] at hpow
      have h2z : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2) % (m : ℤ) = 1 % (m : ℤ) := by exact_mod_cast hpow
      have h2m : (2 : ℤ) % (m : ℤ) = 0 := by
        have : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 + 1) % (m : ℤ) = (1 + 1) % (m : ℤ) := by
          rw [Int.add_emod, h2z, ← Int.add_emod]
        rw [hsq_mod] at this
        norm_num at this
        exact this.symm
      have hdvd2 : (m : ℤ) ∣ 2 := Int.dvd_of_emod_eq_zero h2m
      have : (m : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
      omega
    have hne3 : fibZeros m ≠ 3 := by
      intro h3
      rw [h3] at hpow
      have h3z : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 3) % (m : ℤ) = 1 % (m : ℤ) := by exact_mod_cast hpow
      -- Since a^2 ≡ -1 and a^3 ≡ 1, a ≡ -1, hence a^2 ≡ 1, hence 2 ≡ 0 (mod m)!
      have ha2 : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by simpa [sub_neg_eq_add] using hsq_mod)
      have ha1 : (-(Nat.fib (fibEntry m + 1) : ℤ)) % (m : ℤ) = 1 % (m : ℤ) := by
        have : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 * (Nat.fib (fibEntry m + 1) : ℤ)) % (m : ℤ) =
            ((-1 : ℤ) * (Nat.fib (fibEntry m + 1) : ℤ)) % (m : ℤ) := by
          rw [Int.mul_emod, ha2, ← Int.mul_emod]
        have hpow3' : (Nat.fib (fibEntry m + 1) : ℤ) ^ 2 * (Nat.fib (fibEntry m + 1) : ℤ) =
            (Nat.fib (fibEntry m + 1) : ℤ) ^ 3 := by ring
        rw [hpow3', h3z] at this
        simpa using this.symm
      have h2m : (2 : ℤ) % (m : ℤ) = 0 := by
        have hsq1 : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2) % (m : ℤ) = 1 % (m : ℤ) := by
          have : (-(Nat.fib (fibEntry m + 1) : ℤ)) ^ 2 % (m : ℤ) = 1 ^ 2 % (m : ℤ) := by
            rw [sq, Int.mul_emod, ha1, ← Int.mul_emod, ← sq]
          simpa using this
        have : ((Nat.fib (fibEntry m + 1) : ℤ) ^ 2 + 1) % (m : ℤ) = (1 + 1) % (m : ℤ) := by
          rw [Int.add_emod, hsq1, ← Int.add_emod]
        rw [hsq_mod] at this
        norm_num at this
        exact this.symm
      have hdvd2 : (m : ℤ) ∣ 2 := Int.dvd_of_emod_eq_zero h2m
      have : (m : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
      omega
    omega

private lemma fibEntry_two : fibEntry 2 = 3 := by
  have hz := fibEntry_spec 2 (by omega)
  have hle : fibEntry 2 ≤ 3 := Nat.sInf_le ⟨by omega, by decide⟩
  have hne1 : fibEntry 2 ≠ 1 := by
    intro h; rw [h] at hz; norm_num at hz
  have hne2 : fibEntry 2 ≠ 2 := by
    intro h; rw [h] at hz; norm_num at hz
  omega

private lemma fibEntry_four : fibEntry 4 = 6 := by
  have hz := fibEntry_spec 4 (by omega)
  have hle : fibEntry 4 ≤ 6 := Nat.sInf_le ⟨by omega, by decide⟩
  have h1 : fibEntry 4 ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
  have h2 : fibEntry 4 ≠ 2 := fun h => by rw [h] at hz; norm_num at hz
  have h3 : fibEntry 4 ≠ 3 := fun h => by rw [h] at hz; norm_num at hz
  have h4 : fibEntry 4 ≠ 4 := fun h => by rw [h] at hz; norm_num at hz
  have h5 : fibEntry 4 ≠ 5 := fun h => by rw [h] at hz; norm_num at hz
  omega

private lemma fibEntry_dvd_of_dvd {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    fibEntry d ∣ fibEntry m :=
  (dvd_fib_iff_fibEntry_dvd d hd (fibEntry m)).mp (dvd_trans hdm (fibEntry_spec m hm).2)

private lemma fibEntry_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    fibEntry (a * b) = Nat.lcm (fibEntry a) (fibEntry b) := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  apply Nat.dvd_antisymm
  · apply (dvd_fib_iff_fibEntry_dvd (a * b) hab _).mp
    apply hcop.mul_dvd_of_dvd_of_dvd
    · exact (dvd_fib_iff_fibEntry_dvd a ha _).mpr (Nat.dvd_lcm_left _ _)
    · exact (dvd_fib_iff_fibEntry_dvd b hb _).mpr (Nat.dvd_lcm_right _ _)
  · exact Nat.lcm_dvd
      (fibEntry_dvd_of_dvd ha hab (dvd_mul_right a b))
      (fibEntry_dvd_of_dvd hb hab (dvd_mul_left b a))

private lemma fib_mul_prime_dvd (p r k : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hdvd : p ^ r ∣ Nat.fib k) :
    p ^ (r + 1) ∣ Nat.fib (p * k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hFk : (p ^ r : ℤ) ∣ (Nat.fib (k' + 1) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  rcases hFk with ⟨q, hq⟩
  let a : ℤ := (Nat.fib k' : ℤ)
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![q, q; q, 0]
  have hMk : fibMat ^ (k' + 1) = a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + ((p : ℤ) ^ r) • B := by
    rw [fibMat_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, a, B, Fin.isValue, ite_true, ite_false,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, Nat.fib_add_two] <;> push_cast <;> linarith [hq]
  have hcomm : Commute (((p : ℤ) ^ r) • B) (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul, smul_comm]
  have hpow : fibMat ^ (p * (k' + 1)) =
      (((p : ℤ) ^ r) • B + a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ p := by
    rw [mul_comm, pow_mul, hMk, add_comm]
  rw [hcomm.add_pow] at hpow
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hpow
  have hpk_pos : 1 ≤ p * (k' + 1) := Nat.mul_pos hp.pos (by omega)
  have hlhs : (fibMat ^ (p * (k' + 1))) 0 1 = (Nat.fib (p * (k' + 1)) : ℤ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : p * (k' + 1) ≠ 0) with ⟨m, hm⟩
    rw [hm, fibMat_pow]
    simp
  rw [hlhs] at h01
  have hrhs_dvd : ((p : ℤ) ^ (r + 1)) ∣
      (∑ j ∈ Finset.range (p + 1),
        (((p : ℤ) ^ r) • B) ^ j *
        (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (p - j) *
        (p.choose j : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 := by
    rw [Matrix.sum_apply]
    refine Finset.dvd_sum (fun j _hj => ?_)
    have hterm : ((((p : ℤ) ^ r) • B) ^ j *
        (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (p - j) *
        (p.choose j : Matrix (Fin 2) (Fin 2) ℤ)) =
        (a ^ (p - j) * ((p : ℤ) ^ r) ^ j * (p.choose j : ℤ)) • (B ^ j) := by
      have hmul_nat : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (c : ℕ),
          M * (c : Matrix (Fin 2) (Fin 2) ℤ) = (c : ℤ) • M := by
        intro M c
        induction c with
        | zero => simp
        | succ c ih =>
          push_cast
          rw [mul_add, mul_one, ih, add_smul, one_smul]
      rw [smul_pow, smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, mul_one,
        hmul_nat, smul_smul, smul_smul]
      congr 1
      ring
    rw [hterm, Matrix.smul_apply, smul_eq_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · by_cases hj1 : j = 1
      · subst hj1
        rw [Nat.choose_one_right, pow_one]
        refine dvd_mul_of_dvd_left ?_ _
        refine ⟨a ^ (p - 1), ?_⟩
        rw [pow_succ]; ring
      · have hj2 : 2 ≤ j := by omega
        have hle : r + 1 ≤ r * j := by nlinarith
        have hpow_dvd : ((p : ℤ) ^ (r + 1)) ∣ ((p : ℤ) ^ r) ^ j := by
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) hle
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow_dvd _) _) _
  rw [← h01] at hrhs_dvd
  exact Int.natCast_dvd_natCast.mp (by simpa using hrhs_dvd)

private lemma fibEntry_prime_pow_dvd (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    fibEntry (p ^ e) ∣ p ^ (e - 1) * fibEntry p := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simp
    | succ e' =>
      have hprev : p ^ (e' + 1) ∣ Nat.fib (p ^ e' * fibEntry p) :=
        (dvd_fib_iff_fibEntry_dvd (p ^ (e' + 1)) (pow_pos hp.pos _) _).mpr (ih (by omega))
      have hpos : 1 ≤ p ^ e' * fibEntry p :=
        Nat.mul_pos (pow_pos hp.pos _) (fibEntry_spec p hp.pos).1
      have hnext := fib_mul_prime_dvd p (e' + 1) (p ^ e' * fibEntry p) hp (by omega) hpos hprev
      have hmul : p * (p ^ e' * fibEntry p) = p ^ (e' + 1) * fibEntry p := by
        rw [pow_succ']; ring
      rw [hmul] at hnext
      exact (dvd_fib_iff_fibEntry_dvd (p ^ (e' + 2)) (pow_pos hp.pos _) _).mp hnext

private lemma odd_fibEntry_of_prime_factors (m : ℕ) (hm : 1 ≤ m) (hodd : Odd m)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → Odd (fibEntry p)) :
    Odd (fibEntry m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : fibEntry 1 = 1 := by
        have hz := fibEntry_spec 1 le_rfl
        have hle : fibEntry 1 ≤ 1 := Nat.sInf_le ⟨by omega, by simp⟩
        omega
      rw [h1]; decide
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : Odd p := hodd.of_dvd_nat hpm
      let e := m.factorization p
      have he_pos : 1 ≤ e := by
        have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
        exact this
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      rcases hpe_dvd with ⟨r, hr⟩
      have hr_pos : 1 ≤ r := by
        rcases eq_or_ne r 0 with rfl | hne
        · omega
        · omega
      have hcop : Nat.Coprime (p ^ e) r := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpr
        have hpe1 : p ^ (e + 1) ∣ m := by
          rcases hpr with ⟨t, rfl⟩
          exact ⟨t, by rw [hr, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hr_lt : r < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hr_odd : Odd r := hodd.of_dvd_nat ⟨p ^ e, by rw [hr, mul_comm]⟩
      have hzr_odd : Odd (fibEntry r) := ih r hr_lt hr_pos hr_odd (fun q hq hqr =>
        hprimes q hq (dvd_trans hqr ⟨p ^ e, by rw [hr, mul_comm]⟩))
      have hzpe_odd : Odd (fibEntry (p ^ e)) := by
        have hdvd := fibEntry_prime_pow_dvd p hp e he_pos
        have hpow_odd : Odd (p ^ (e - 1)) := hp_odd.pow
        exact (hpow_odd.mul (hprimes p hp hpm)).of_dvd_nat hdvd
      rw [hr, fibEntry_mul_coprime (pow_pos hp.pos _) hr_pos hcop]
      exact (hzpe_odd.mul hzr_odd).of_dvd_nat (Nat.lcm_dvd_mul _ _)

lemma solve_a053029 :
    ∀ m : ℕ, 1 ≤ m →
      (fibZeros m = 4 ↔
        (Odd m ∧ 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → fibZeros p = 4) ∨
        (∃ k : ℕ, m = 2 * k ∧ Odd k ∧ 1 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → fibZeros p = 4)) := by
  intro m hm
  rw [fibZeros_eq_four_iff m hm]
  constructor
  · rintro ⟨hm3, hodd_z⟩
    have hnot4 : ¬ 4 ∣ m := by
      intro h4m
      have hdvd := fibEntry_dvd_of_dvd (by omega : 1 ≤ 4) hm h4m
      rw [fibEntry_four] at hdvd
      have h2 : 2 ∣ fibEntry m := dvd_trans (by decide : 2 ∣ 6) hdvd
      rcases h2 with ⟨t, ht⟩
      rcases hodd_z with ⟨s, hs⟩
      omega
    by_cases h2m : 2 ∣ m
    · rcases h2m with ⟨k, rfl⟩
      have hk_odd : Odd k := by
        rw [Nat.odd_iff]
        by_contra h
        have : 2 ∣ k := by omega
        rcases this with ⟨t, rfl⟩
        exact hnot4 ⟨t, by ring⟩
      have hk1 : 1 < k := by omega
      refine Or.inr ⟨k, rfl, hk_odd, hk1, ?_⟩
      intro p hp hpk
      rw [fibZeros_eq_four_iff p hp.pos]
      have hp_odd : Odd p := hk_odd.of_dvd_nat hpk
      have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
      have hzp : fibEntry p ∣ fibEntry (2 * k) :=
        fibEntry_dvd_of_dvd hp.pos hm (dvd_trans hpk (dvd_mul_left k 2))
      exact ⟨hp3, hodd_z.of_dvd_nat hzp⟩
    · have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
      refine Or.inl ⟨hm_odd, by omega, ?_⟩
      intro p hp hpm
      rw [fibZeros_eq_four_iff p hp.pos]
      have hp_odd : Odd p := hm_odd.of_dvd_nat hpm
      have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
      have hzp : fibEntry p ∣ fibEntry m := fibEntry_dvd_of_dvd hp.pos hm hpm
      exact ⟨hp3, hodd_z.of_dvd_nat hzp⟩
  · rintro (⟨hm_odd, hm1, hall⟩ | ⟨k, rfl, hk_odd, hk1, hall⟩)
    · have hm3 : 3 ≤ m := by rcases hm_odd with ⟨t, ht⟩; omega
      refine ⟨hm3, odd_fibEntry_of_prime_factors m hm hm_odd (fun p hp hpm => ?_)⟩
      exact ((fibZeros_eq_four_iff p hp.pos).mp (hall p hp hpm)).2
    · have hzk_odd : Odd (fibEntry k) :=
        odd_fibEntry_of_prime_factors k (by omega) hk_odd (fun p hp hpk =>
          ((fibZeros_eq_four_iff p hp.pos).mp (hall p hp hpk)).2)
      have hcop : Nat.Coprime 2 k := by
        rw [Nat.coprime_two_left]
        exact hk_odd
      have hlcm : fibEntry (2 * k) = Nat.lcm (fibEntry 2) (fibEntry k) :=
        fibEntry_mul_coprime (by omega) (by omega) hcop
      rw [hlcm, fibEntry_two]
      refine ⟨by omega, ?_⟩
      have hodd3 : Odd 3 := by decide
      exact (hodd3.mul hzk_odd).of_dvd_nat (Nat.lcm_dvd_mul 3 (fibEntry k))

end OMA.P_oeis_a053029

theorem OMA.solution : type_of% @OMA.S_oeis_a053029.main :=
  OMA.P_oeis_a053029.solve_a053029
