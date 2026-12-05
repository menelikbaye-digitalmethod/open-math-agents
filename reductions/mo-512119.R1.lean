import OMAStatements.S_mo_512119

namespace OMA.R_mo_512119_R1

/-!
For heights at least four, a nonconstant polynomial in the entire coefficient
box which takes prime values at 2 through M automatically has constant term
one and prime value at one. The only possible composite at one after the
small-prime congruences is the square of a prime height.

Caelinya's question (https://mathoverflow.net/q/512119) gives the constant-term
obstruction, the congruence at p+1, and the small witnesses. The alternating
evaluation below rules out the remaining square without imposing a sieve
condition at one.

The cutoff four is sharp with a variable constant term. At height three,
the polynomial x takes prime values at two and three.
-/

private lemma sum_le_evaluation {M x : ℕ} (a : Fin M → ℕ) (hx : 1 ≤ x) :
    1 + ∑ i, a i ≤ 1 + ∑ i, a i * x ^ (i.val + 1) := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  simpa using Nat.mul_le_mul_left (a i) (one_le_pow₀ hx (n := i.val + 1))

-- In the prime-square boundary case the total deficit from the maximal
-- coefficient vector is one. Its alternating sum supplies a proper divisor.
private lemma exclude_square {M : ℕ} (hM : 5 ≤ M) (hprime : M.Prime)
    (a : Fin M → ℕ) (ha : ∀ i, a i ≤ M)
    (hsquare : 1 + ∑ i, a i = M * M)
    (htail : ∀ x : ℕ, 2 ≤ x → x ≤ M → (1 + ∑ i, a i * x ^ (i.val + 1)).Prime) :
    False := by
  let s : ℤ := ∑ i, (a i : ℤ) * (-1 : ℤ) ^ (i.val + 1)
  have hodd : Odd M := hprime.odd_of_ne_two (by omega)
  have hsign : ∑ i : Fin M, (-1 : ℤ) ^ (i.val + 1) = -1 := by
    simp [pow_succ, Fin.sum_neg_one_pow, Nat.not_even_iff_odd.mpr hodd]
  have hsum : 1 + ∑ i, (a i : ℤ) = (M : ℤ) * M := by exact_mod_cast hsquare
  have hdef : ∑ i : Fin M, ((M : ℤ) - a i) = 1 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hdist := Finset.abs_sum_le_sum_abs
    (fun i : Fin M ↦ ((M : ℤ) - a i) * (-1 : ℤ) ^ (i.val + 1)) Finset.univ
  have hnonneg (i : Fin M) : 0 ≤ (M : ℤ) - a i := sub_nonneg.mpr (by exact_mod_cast ha i)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (hnonneg _), hdef] at hdist
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsign, mul_neg, mul_one] at hdist
  change |-(M : ℤ) - s| ≤ 1 at hdist
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
  let d := (-(1 + s)).toNat
  have hd : (d : ℤ) = -(1 + s) := Int.toNat_of_nonneg (by omega)
  let x := d - 1
  have hx : x + 1 = d := by dsimp [x]; omega
  have hxge : 2 ≤ x := by omega
  have hxle : x ≤ M := by omega
  have hxZ : (x : ℤ) + 1 = d := by exact_mod_cast hx
  have hm : (x : ℤ) ≡ -1 [ZMOD (d : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by linarith⟩
  have hc : (1 + ∑ i, (a i : ℤ) * (x : ℤ) ^ (i.val + 1)) ≡ 1 + s [ZMOD (d : ℤ)] :=
    (Int.ModEq.refl _).add (Int.ModEq.sum fun i _ ↦ (hm.pow _).mul_left (a i))
  have hdvdZ := hc.dvd_iff.mpr (show (d : ℤ) ∣ 1 + s from ⟨-1, by linarith⟩)
  have hdvd : d ∣ 1 + ∑ i, a i * x ^ (i.val + 1) := by exact_mod_cast hdvdZ
  have hsize := sum_le_evaluation a (show 1 ≤ x by omega)
  rw [hsquare] at hsize
  have hdle : d ≤ M := by omega
  exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) (by nlinarith) (htail x hxge hxle)

private lemma first_value_prime {M : ℕ} (hM : 4 ≤ M)
    (a : Fin M → ℕ) (ha : ∀ i, a i ≤ M) (hnz : ∃ i, a i ≠ 0)
    (htail : ∀ x : ℕ, 2 ≤ x → x ≤ M → (1 + ∑ i, a i * x ^ (i.val + 1)).Prime) :
    (1 + ∑ i, a i).Prime := by
  let n := 1 + ∑ i, a i
  obtain ⟨j, hj⟩ := hnz
  have hjle : a j ≤ ∑ i, a i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) (Finset.mem_univ j)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hmax : n ≤ M * M + 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i)
    simpa [n, add_comm] using Nat.add_le_add_right h 1
  change n.Prime
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd _
  have hsq : p * p ≤ n := by simpa [p, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
  have hMp : M ≤ p := by
    by_contra! hlt
    have hbase : p + 1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
    have hmod : (1 + ∑ i, a i * (p + 1) ^ (i.val + 1)) ≡ n [MOD p] := by
      apply (Nat.ModEq.refl 1).add
      apply Nat.ModEq.sum
      intro i _
      simpa using (hbase.pow (i.val + 1)).mul_left (a i)
    have hd := (hmod.dvd_iff (dvd_refl p)).mpr hdvd
    have hm := sum_le_evaluation a (show 1 ≤ p + 1 by omega)
    change n ≤ _ at hm
    have htwo := hp.two_le
    exact Nat.not_prime_of_dvd_of_lt hd htwo (by nlinarith [Nat.mul_le_mul_left p htwo])
      (htail (p + 1) (by omega) (by omega))
  have hpM : p = M := by
    by_contra hne
    have h := Nat.mul_self_le_mul_self (show M + 1 ≤ p by omega)
    nlinarith
  rw [hpM] at hp hdvd hsq
  have heq : n = M * M := by
    by_contra hne
    have hplus : n = M * M + 1 := by omega
    rw [hplus, Nat.dvd_add_right (dvd_mul_right M M)] at hdvd
    have := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  have hM4 : M ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  exact exclude_square (by omega) hp a ha heq htail

private lemma constant_eq_one {M c : ℕ} (hM : 4 ≤ M) (hc : c ≤ M)
    (a : Fin M → ℕ) (hnz : ∃ i, a i ≠ 0)
    (htail : ∀ x : ℕ, 2 ≤ x → x ≤ M → (c + ∑ i, a i * x ^ (i.val + 1)).Prime) :
    c = 1 := by
  by_contra hc1
  have hd (x : ℕ) : x ∣ ∑ i, a i * x ^ (i.val + 1) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (dvd_pow_self x (by omega)) _
  have hc0 : c ≠ 0 := by
    intro h
    have hp4 := htail 4 (by decide) hM
    rw [h, zero_add] at hp4
    rcases hp4.eq_one_or_self_of_dvd 4 (hd 4) with hfour | hfour
    · omega
    · rw [← hfour] at hp4
      exact (by decide : ¬ Nat.Prime 4) hp4
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime hc1
  have hpc : p ≤ c := Nat.minFac_le (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨i, hi⟩ := hnz
  have hterm : 0 < a i * p ^ (i.val + 1) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun j ↦ a j * p ^ (j.val + 1)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.not_prime_of_dvd_of_lt (dvd_add (Nat.minFac_dvd c) (hd p)) hp2
    (by omega) (htail p hp2 (hpc.trans hc))

/-- Recover both endpoint conditions from the shortened interval. -/
theorem endpoints_of_prime_values {M c : ℕ} (hM : 4 ≤ M) (hc : c ≤ M)
    (a : Fin M → ℕ) (ha : ∀ i, a i ≤ M) (hnz : ∃ i, a i ≠ 0)
    (htail : ∀ x : ℕ, 2 ≤ x → x ≤ M → (c + ∑ i, a i * x ^ (i.val + 1)).Prime) :
    c = 1 ∧ (c + ∑ i, a i).Prime := by
  obtain rfl := constant_eq_one hM hc a hnz htail
  exact ⟨rfl, first_value_prime hM a ha hnz htail⟩

-- Count homogeneous linear prime patterns in all M+1 coefficient variables.
-- The diagonal consists of the prime constant polynomials and has size π(M).
def H1 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ¬ M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_512119.main := by
  intro hcomposite hprime M hM
  by_cases hlarge : 4 ≤ M
  · let good := Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime
    have hcount : M.primeCounting < good.card :=
      Classical.byCases (hprime M hlarge) (hcomposite M hlarge)
    have hex : ∃ b ∈ good, b.2 ≠ 0 := by
      by_contra! hall
      have hmap : Set.MapsTo (fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦ b.1.val)
          (good : Set _) (M.primesLE : Set ℕ) := by
        intro b hb
        have h2 := (Finset.mem_filter.mp hb).2 ⟨2, by omega⟩ (le_refl 2)
        exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ b.1.isLt, by simpa [hall b hb] using h2⟩
      have hinj : (good : Set _).InjOn
          (fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦ b.1.val) := by
        intro b hb d hd h
        exact Prod.ext (Fin.ext h) ((hall b hb).trans (hall d hd).symm)
      have hle := Finset.card_le_card_of_injOn _ hmap hinj
      rw [Nat.primesLE_card_eq_primeCounting] at hle
      omega
    obtain ⟨b, hb, hbpos⟩ := hex
    let a : Fin M → ℕ := fun i ↦ (b.2 i).val
    have ha (i) : a i ≤ M := Nat.le_of_lt_succ (b.2 i).isLt
    have hnz : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact hbpos (funext fun i ↦ Fin.ext (hz i))
    have htail (x : ℕ) (hx : 2 ≤ x) (hxm : x ≤ M) :
        (b.1.val + ∑ i, a i * x ^ (i.val + 1)).Prime :=
      (Finset.mem_filter.mp hb).2 ⟨x, by omega⟩ hx
    have ⟨hc, hone⟩ := endpoints_of_prime_values hlarge (Nat.le_of_lt_succ b.1.isLt) a ha hnz htail
    rw [hc] at hone htail
    refine ⟨a, ha, hnz, fun x hx hxm ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx
    · simpa using hone
    · exact htail x hx hxm
  · interval_cases M
    · exact ⟨![1], by decide, ⟨0, by decide⟩, fun x hx hxm ↦ by
        interval_cases x; decide⟩
    · exact ⟨![1, 0], by decide, ⟨0, by decide⟩, fun x hx hxm ↦ by
        interval_cases x <;> decide⟩
    · exact ⟨![2, 0, 0], by decide, ⟨0, by decide⟩, fun x hx hxm ↦ by
        interval_cases x <;> decide⟩

end OMA.R_mo_512119_R1
