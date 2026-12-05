import OMAStatements.S_oeis_a088250
import Mathlib

-- Reduction oeis-a088250.R1 of A088250: a(n) is the smallest number k such that r*k + 1 is prime for all r = 1 to n.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.


namespace OMA.R_oeis_a088250_R1


private theorem cutoff_le_succ {n k : ℕ}
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime) : n ≤ k + 1 := by
  by_contra! hle
  have hp := h (k + 2) (by omega) (by omega)
  rw [show (k + 2) * k + 1 = (k + 1) ^ 2 by ring] at hp
  exact (Nat.Prime.not_prime_pow (by decide) : ¬ ((k + 1) ^ 2).Prime) hp

private theorem small_prime_dvd {n k p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (hpk : p ≤ k)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime) : p ∣ k := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hndvd
  have hknz : (k : ZMod p) ≠ 0 := fun he ↦ hndvd ((ZMod.natCast_eq_zero_iff k p).mp he)
  let a : ZMod p := -(k : ZMod p)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hknz)
  have ha1 : 1 ≤ a.val := by
    have han : a.val ≠ 0 := fun he ↦ ha ((ZMod.val_eq_zero a).mp he)
    omega
  have har : a.val ≤ n := a.val_lt.le.trans hpn
  have hpa : p ∣ a.val * k + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    dsimp [a]
    rw [neg_mul, inv_mul_cancel₀ hknz, neg_add_cancel]
  have he := ((h a.val ha1 har).dvd_iff_eq hp.ne_one).mp hpa
  have hk := Nat.mul_le_mul_right k ha1
  simp only [one_mul] at hk
  omega

private theorem cutoff_add_two_le {n k : ℕ} (hn : 4 ≤ n)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime) : n + 2 ≤ k := by
  have hle := cutoff_le_succ h
  by_contra! hlt
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show k - 1 ≠ 1 by omega)
  have hpk := Nat.le_of_dvd (show 0 < k - 1 by omega) hpd
  have hdiv := small_prime_dvd hp (by omega : p ≤ n) (by omega : p ≤ k) h
  have h1 : p ∣ 1 := by
    simpa only [show k - (k - 1) = 1 by omega] using Nat.dvd_sub hdiv hpd
  exact hp.not_dvd_one h1

private theorem primorial_dvd_parameter {n k : ℕ} (hn : 4 ≤ n)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime) : primorial n ∣ k := by
  have hk := cutoff_add_two_le hn h
  rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial n)]
  refine (Nat.prod_primeFactors_dvd_iff (show k ≠ 0 by omega)).mpr ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := hpp.dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.mem_primeFactors.mpr ⟨hpp, small_prime_dvd hpp hpn (by omega) h, by omega⟩

private theorem witness_iff_primorial {n : ℕ} (hn : 4 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime) ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n →
        (r * (primorial n * t) + 1).Prime := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨t, rfl⟩ := primorial_dvd_parameter hn h
    have ht : 1 ≤ t := by
      by_contra! hzero
      have : t = 0 := by omega
      simp [this] at hk
    exact ⟨t, ht, h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨primorial n * t, Nat.mul_pos (primorial_pos n) ht, h⟩


private theorem next_prime_of_gap {i p q : ℕ} (hi : Nat.nth Nat.Prime i = p)
    (hpq : p < q) (hq : q.Prime) (hgap : ∀ t, p < t → t < q → ¬t.Prime) :
    Nat.nth Nat.Prime (i + 1) = q := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount : Nat.nth Nat.Prime q.primeCounting' = q := Nat.nth_count hq
  have hidx : i < q.primeCounting' := hmono.lt_iff_lt.mp (by rwa [hi, hcount])
  have hle : Nat.nth Nat.Prime (i + 1) ≤ q := by
    rw [← hcount]
    exact hmono.monotone (Nat.succ_le_iff.mpr hidx)
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← hi]
    exact hmono (by omega)
  by_contra hne
  exact hgap _ hlt (lt_of_le_of_ne hle hne) (Nat.prime_nth_prime _)

private theorem nth_of_prime_progression {p d n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hprime : ∀ j : ℕ, j < n → (p + j * d).Prime)
    (hcover : ∀ q : ℕ, p ≤ q → q ≤ p + (n - 1) * d → q.Prime →
      ∃ j : ℕ, j < n ∧ q = p + j * d) :
    ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧
      ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) = p + j * d := by
  have hp : p.Prime := by simpa using hprime 0 hn
  let i := p.primeCounting'
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  induction j with
  | zero => simpa using hi
  | succ j ih =>
    have hj' : j < n := by omega
    have hstep : j * d < (j + 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
    rw [show i + (j + 1) = i + j + 1 by omega]
    refine next_prime_of_gap (ih hj') (Nat.add_lt_add_left hstep _) (hprime _ hj) ?_
    intro q hqlo hqhi hq
    have hend : (j + 1) * d ≤ (n - 1) * d := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨k, _, hk⟩ := hcover q (by omega) (by omega) hq
    have hl : j < k := by
      by_contra! hab
      have := Nat.mul_le_mul_right d hab
      omega
    have hu : k < j + 1 := by
      by_contra! hab
      have := Nat.mul_le_mul_right d hab
      omega
    omega


private theorem linear_prime_forms_small {n : ℕ} (hn : n ≤ 6) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime := by
  refine ⟨25410, by decide, fun r hlo hhi ↦ ?_⟩
  have hr : r ≤ 6 := hhi.trans hn
  interval_cases r <;> norm_num

/-- The permitted residue set of an affine progression avoids at least one
root class for each prime, under the stated hypotheses on the two slopes. -/
private theorem affine_admissible {A C d n : ℕ}
    (hd : ∀ q : ℕ, q.Prime → q ≤ n → q ∣ d)
    (hC : ∀ q : ℕ, q.Prime → q ∣ C → ∀ j : ℕ, j < n → ¬ q ∣ A + j * d) :
    ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j : ℕ, j < n → ¬ q ∣ A + C * t + j * d := by
  intro q hq
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  by_cases hdiv : q ∣ C
  · refine ⟨0, fun j hj ↦ ?_⟩
    simpa only [mul_zero, add_zero] using hC q hq hdiv j hj
  have hC0 : (C : ZMod q) ≠ 0 := fun h ↦ hdiv ((ZMod.natCast_eq_zero_iff C q).mp h)
  by_cases hsmall : q ≤ n
  · have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr (hd q hq hsmall)
    by_cases hA : (A : ZMod q) = 0
    · refine ⟨1, fun j _ h ↦ ?_⟩
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
      exact hC0 (by simpa [hA, hd0] using hz)
    · refine ⟨0, fun j _ h ↦ ?_⟩
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
      exact hA (by simpa [hd0] using hz)
  · let root (j : ℕ) : ZMod q := -((A : ZMod q) + j * d) / C
    let bad := (Finset.range n).image root
    have hcard : bad.card ≤ n := Finset.card_image_le.trans_eq (Finset.card_range n)
    have havoid : ∃ r : ZMod q, r ∉ bad := by
      by_contra! h
      have heq : bad = Finset.univ := Finset.eq_univ_of_forall h
      rw [heq, Finset.card_univ, ZMod.card] at hcard
      exact hsmall hcard
    obtain ⟨r, hr⟩ := havoid
    refine ⟨r.val, fun j hj h ↦ hr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩)⟩
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    apply (div_eq_iff hC0).mpr
    linear_combination -hz


private theorem prime_gt_of_modulus_dvd {L s q : ℕ} (hq : q.Prime)
    (h : q ∣ L.factorial * s + 1) : L < q := by
  by_contra! hqL
  have hD := (hq.dvd_factorial.mpr hqL).mul_right s
  have h1 : q ∣ 1 := by
    simpa using Nat.dvd_sub h hD
  exact hq.ne_one (Nat.dvd_one.mp h1)

private theorem crt_moduli_coprime {L s u : ℕ} (hs : s ≤ L) (hu : u ≤ L) (hne : s ≠ u) :
    Nat.Coprime (L.factorial * s + 1) (L.factorial * u + 1) := by
  by_contra hc
  obtain ⟨q, hq, hq₁, hq₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hL := prime_gt_of_modulus_dvd hq hq₁
  let : Fact q.Prime := ⟨hq⟩
  have h₁ := (ZMod.natCast_eq_zero_iff _ q).mpr hq₁
  have h₂ := (ZMod.natCast_eq_zero_iff _ q).mpr hq₂
  push_cast at h₁ h₂
  have hD : (L.factorial : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hq.dvd_factorial]
    omega
  have he : (s : ZMod q) = (u : ZMod q) :=
    mul_left_cancel₀ hD (add_right_cancel (h₁.trans h₂.symm))
  have hmm := (ZMod.natCast_eq_natCast_iff' s u q).mp he
  rw [Nat.mod_eq_of_lt (hs.trans_lt hL), Nat.mod_eq_of_lt (hu.trans_lt hL)] at hmm
  exact hne hmm

private theorem composite_gaps (n d : ℕ) :
    let L := (n - 1) * d
    let S := (Finset.range (L + 1)).filter (fun s => ¬ d ∣ s)
    let C := ∏ s ∈ S, (L.factorial * s + 1)
    ∃ A < C, 0 < C ∧
      (∀ s ∈ S, (L.factorial * s + 1) ∣ A + s) ∧
      (∀ q : ℕ, q.Prime → q ∣ C → ∀ j < n, ¬ q ∣ A + j * d) ∧
      (∀ t : ℕ, 0 < t → ∀ s ≤ (n - 1) * d, ¬ d ∣ s → ¬ (A + C * t + s).Prime) := by
  let L := (n - 1) * d
  let S := (Finset.range (L + 1)).filter (fun s => ¬ d ∣ s)
  let m := fun s : ℕ => L.factorial * s + 1
  let a := fun s : ℕ => m s - s
  have hpos (s : ℕ) : 0 < m s := by dsimp [m]; omega
  have hsub (s : ℕ) : s ≤ m s := by
    calc
      s = 1 * s := by simp
      _ ≤ L.factorial * s := Nat.mul_le_mul_right s (Nat.factorial_pos L)
      _ ≤ m s := Nat.le_succ _
  have hS (s : ℕ) (hs : s ∈ S) : s ≤ L := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
  have hpair : Set.Pairwise (↑S : Set ℕ) (fun s u => Nat.Coprime (m s) (m u)) := by
    intro s hs u hu hne
    exact crt_moduli_coprime (hS s hs) (hS u hu) hne
  let nz := fun s (_ : s ∈ S) => (hpos s).ne'
  let crt := Nat.chineseRemainderOfFinset a m S nz hpair
  let A : ℕ := crt
  let C := ∏ s ∈ S, m s
  have hC : 0 < C := Finset.prod_pos (fun s _ => hpos s)
  have hAt (s : ℕ) (hs : s ∈ S) : m s ∣ A + s := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      A + s ≡ a s + s [MOD m s] := (crt.prop s hs).add_right s
      _ ≡ m s [MOD m s] := by dsimp [a]; rw [Nat.sub_add_cancel (hsub s)]
      _ ≡ 0 [MOD m s] := Nat.modulus_modEq_zero
  have hA : A < C := Nat.chineseRemainderOfFinset_lt_prod a m nz hpair
  refine ⟨A, hA, hC, hAt, ?_, ?_⟩
  · intro q hq hqC j hj hAtj
    obtain ⟨s, hs, hqm⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff m).mp hqC
    have hbig : L < q := prime_gt_of_modulus_dvd hq hqm
    have hAts : q ∣ A + s := hqm.trans (hAt s hs)
    have hAtjZ := (ZMod.natCast_eq_zero_iff _ q).mpr hAtj
    have hAtsZ := (ZMod.natCast_eq_zero_iff _ q).mpr hAts
    simp only [Nat.cast_add] at hAtjZ hAtsZ
    have hmod := (ZMod.natCast_eq_natCast_iff' s (j * d) q).mp
      (add_left_cancel (hAtsZ.trans hAtjZ.symm))
    have hjd : j * d ≤ L := Nat.mul_le_mul_right d (by omega)
    rw [Nat.mod_eq_of_lt ((hS s hs).trans_lt hbig), Nat.mod_eq_of_lt (hjd.trans_lt hbig)] at hmod
    exact (Finset.mem_filter.mp hs).2 (hmod ▸ dvd_mul_left d j)
  · intro t ht s hs hds hp
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hds⟩
    have hsm : m s ∣ C := Finset.dvd_prod_of_mem m hsS
    have hprime : m s ∣ A + C * t + s := by
      rw [add_right_comm]
      exact dvd_add (hAt s hsS) (hsm.mul_right t)
    have hs0 : 0 < s := by by_contra! hs0; simp [show s = 0 by omega] at hds
    have hml : m s ≤ C := Nat.le_of_dvd hC hsm
    have htm : C ≤ C * t := by
      simpa using Nat.mul_le_mul_left C (show 1 ≤ t by omega)
    have hm1 : m s ≠ 1 := by
      have hmul : 0 < L.factorial * s := Nat.mul_pos (Nat.factorial_pos _) hs0
      dsimp [m]
      omega
    have heq : m s = A + C * t + s := ((Nat.dvd_prime hp).mp hprime).resolve_left hm1
    omega

private theorem nth_of_nonmultiples_composite {p n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hprime : ∀ j : ℕ, j < n → (p + j * d).Prime)
    (hgap : ∀ s ≤ (n - 1) * d, ¬ d ∣ s → ¬ (p + s).Prime) :
    ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧
      ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) = p + j * d := by
  apply nth_of_prime_progression hn hd hprime
  intro q hlo hhi hq
  have hsub : p + (q - p) = q := by omega
  have hdvd : d ∣ q - p := by
    by_contra h
    exact hgap _ (by omega) h (by rwa [hsub])
  obtain ⟨j, hj⟩ := hdvd
  have hjd : j * d ≤ (n - 1) * d := by rw [mul_comm j, ← hj]; omega
  have hjn : j < n := by
    by_contra! h
    have hh : (n - 1) * d < j * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
    omega
  exact ⟨j, hjn, by rw [mul_comm j, ← hj, hsub]⟩

private theorem infinite_from_arbitrarily_long
    (h : ∀ n : ℕ, 3 ≤ n →
      ∃ i d : ℕ, 0 < d ∧ ∀ j : ℕ, j < n →
        Nat.nth Nat.Prime (i + j) = Nat.nth Nat.Prime i + j * d)
    (n : ℕ) :
    Set.Infinite {i : ℕ | ∃ d : ℕ, 0 < d ∧
      ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) = Nat.nth Nat.Prime i + j * d} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨i, d, hd, hex⟩ := h (n + B + 3) (by omega)
  let k := B + 1
  refine ⟨i + k, ⟨d, hd, ?_⟩, by dsimp [k]; omega⟩
  intro j hj
  have hk : k < n + B + 3 := by dsimp [k]; omega
  have hkj : k + j < n + B + 3 := by dsimp [k]; omega
  rw [add_assoc i k j, hex _ hkj, hex _ hk, Nat.add_mul, add_assoc]

/-- Dickson's one-variable family after the necessary primorial normalization.
The lengths through six have explicit prime witnesses. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n →
  ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * (primorial n * m) + 1).Prime

/-- One prime occurrence for the admissible affine family associated to a
specific Chinese remainder class. The moduli force every intervening offset
to be composite, so arbitrary lengths then give infinitely many starts. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let d := n.factorial
  let L := (n - 1) * d
  let S := (Finset.range (L + 1)).filter (fun s => ¬ d ∣ s)
  let C := ∏ s ∈ S, (L.factorial * s + 1)
  ∀ A < C,
    (∀ s ∈ S, (L.factorial * s + 1) ∣ A + s) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j : ℕ, j < n → ¬ q ∣ A + C * t + j * d) →
    ∃ t : ℕ, 0 < t ∧ ∀ j : ℕ, j < n → (A + C * t + j * d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088250.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases hsmall : n ≤ 6
    · exact linear_prime_forms_small hsmall
    exact (witness_iff_primorial (by omega : 4 ≤ n)).mpr (h1 n (by omega))
  · intro n hn
    apply infinite_from_arbitrarily_long _ n
    intro k hk
    let d := k.factorial
    let L := (k - 1) * d
    let S := (Finset.range (L + 1)).filter (fun s => ¬ d ∣ s)
    let C := ∏ s ∈ S, (L.factorial * s + 1)
    obtain ⟨A, hA, _, hdiv, hgood, hgap⟩ := composite_gaps k d
    have hlocal : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j : ℕ, j < k →
        ¬ q ∣ A + C * t + j * d :=
      affine_admissible (fun q hq hqk => Nat.dvd_factorial hq.pos hqk) hgood
    obtain ⟨t, ht, hprime⟩ := h2 k hk A hA hdiv hlocal
    obtain ⟨i, hi, hterms⟩ := nth_of_nonmultiples_composite (n := k) (by omega)
      (Nat.factorial_pos k) hprime (hgap t ht)
    exact ⟨i, d, Nat.factorial_pos _, by simpa only [hi] using hterms⟩

end OMA.R_oeis_a088250_R1
