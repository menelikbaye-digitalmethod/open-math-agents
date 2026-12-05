import OMAReductions.R_oeis_a007921_R1
import Mathlib

/-!
# Prime differences with prescribed least starts

Dirichlet's theorem supplies primes in a specified reduced class preceded
by an arbitrary finite run of composite numbers. This determines exactly
which congruence classes contain unbounded differences with a specified
least starting prime. A single prime sequence realizes every pairwise
difference with the lower endpoint as its least start.

For a target k still missing after testing small starts, iteration of the
least prime factor of k+q produces a nontrivial cycle of small primes.
Two-cycles have an explicit factorization. Longer cycles have a
size constraint on their largest vertex.
-/

namespace A7921Gap

theorem exists_prime_gap_modEq (M r B N : ℕ) (hM : 0 < M) (hr : r.Coprime M) :
    ∃ P > max N B, P.Prime ∧ P ≡ r [MOD M] ∧
      ∀ d, 1 ≤ d → d ≤ B → ¬ (P - d).Prime := by
  obtain ⟨u, hu, hpu, hur⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max M (B + 2)) hM.ne' hr
  have huM : M < u := lt_of_le_of_lt (le_max_left ..) hu
  have huB : B + 2 < u := lt_of_le_of_lt (le_max_right ..) hu
  have hc : u.Coprime (M * (u - 1).factorial) :=
    (hpu.coprime_iff_not_dvd.mpr (fun hd => (not_lt_of_ge (Nat.le_of_dvd hM hd)) huM)).mul_right
      (hpu.coprime_factorial_of_lt (by omega))
  obtain ⟨P, hP, hpP, hPu⟩ := Nat.forall_exists_prime_gt_and_modEq (max N u)
    (Nat.mul_pos hM (Nat.factorial_pos _)).ne' hc
  have huP : u < P := lt_of_le_of_lt (le_max_right ..) hP
  have hNP : N < P := lt_of_le_of_lt (le_max_left ..) hP
  refine ⟨P, max_lt hNP (by omega), hpP, (hPu.of_dvd (dvd_mul_right ..)).trans hur, ?_⟩
  intro d hd₁ hdB hp
  have hf : u - d ∣ (u - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hm : P - d ≡ u - d [MOD u - d] :=
    (hPu.sub_right (by omega) (by omega)).of_dvd (hf.trans (dvd_mul_left ..))
  have hz : u - d ≡ 0 [MOD u - d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rcases hp.eq_one_or_self_of_dvd _ (Nat.modEq_zero_iff_dvd.mp (hm.trans hz)) with he | he <;> omega

theorem exists_prime_gap_modEq_least_start (M r B N : ℕ) (hM : 0 < M) (hr : r.Coprime M) :
    ∃ P > max N B, P.Prime ∧ P ≡ r [MOD M] ∧
      ∀ q, 7 ≤ q → q ≤ B → q.Prime →
        IsLeast {p : ℕ | p.Prime ∧ ((P - q) + p).Prime} q := by
  obtain ⟨P, hP, hpP, hrP, hgap⟩ := exists_prime_gap_modEq M r B N hM hr
  have hBP : B < P := lt_of_le_of_lt (le_max_right ..) hP
  refine ⟨P, hP, hpP, hrP, ?_⟩
  intro q _ hqB hq
  refine ⟨⟨hq, by rwa [Nat.sub_add_cancel (by omega : q ≤ P)]⟩, ?_⟩
  intro p hp
  by_contra! hpq
  have he : P - (q - p) = P - q + p := by omega
  exact hgap (q - p) (by omega) (by omega) (he ▸ hp.2)

end A7921Gap

namespace PrimeGapStarts

/-- A reduced upper-prime class is exactly the local condition for one
prescribed odd prime to occur as the least starting prime of unbounded gaps. -/
theorem exact_start_classes
    {q M : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hM : 0 < M) (a : ℕ) :
    (q+a).Coprime M ↔ ∀ N : ℕ, ∃ k > N, Even k ∧ k ≡ a [MOD M] ∧
      (q+k).Prime ∧ ∀ t : ℕ, 2 ≤ t → t < q → ¬ (t+k).Prime := by
  constructor
  · intro hc N
    obtain ⟨P,hP,hprime,hres,hblock⟩ := A7921Gap.exists_prime_gap_modEq M (q+a) q (N+q) hM hc
    let k := P-q
    have heq : q+k=P := by dsimp [k]; omega
    have he : Even k := by
      have := hq.eq_two_or_odd
      have := hprime.eq_two_or_odd
      rw [Nat.even_iff]
      omega
    refine ⟨k, by dsimp [k]; omega, he, ?_, heq ▸ hprime, ?_⟩
    · apply (Nat.ModEq.refl q (n := M)).add_left_cancel
      rwa [heq]
    · intro t ht htq
      have hh := hblock (q-t) (by omega) (by omega)
      rwa [show P-(q-t) = t+k by omega] at hh
  · intro h
    obtain ⟨k,hk,_,hmod,hp,_⟩ := h M
    have hcop : (q+k).Coprime M := hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd hM hd
      omega)
    change (q+a).gcd M = 1
    rw [← (hmod.add_left q).gcd_eq]
    exact hcop


/-- A single infinite sequence of primes realizes every pairwise difference
in the residual class, with the lower endpoint as its exact least start. -/
theorem simultaneous_exact_starts :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ i, 7 ≤ w i ∧ (w i).Prime) ∧
      ∀ i j, i < j →
        let k := w j - w i
        0 < k ∧ 6 ∣ k ∧ ¬ (k+5).Prime ∧ (w i+k).Prime ∧
        ∀ t, 2 ≤ t → t < w i → ¬ (t+k).Prime := by
  classical
  have next (B : ℕ) := A7921Gap.exists_prime_gap_modEq 6 1 B B (by decide) (by decide)
  choose g hg using next
  let w : ℕ → ℕ := Nat.rec 7 (fun _ prev => g prev)
  have hsucc (j : ℕ) : w (j+1) = g (w j) := rfl
  have hmono : StrictMono w := strictMono_nat_of_lt_succ fun j => by
    rw [hsucc]
    simpa using (hg (w j)).1
  have hpr (j : ℕ) : (w j).Prime ∧ w j ≡ 1 [MOD 6] := by
    cases j with
    | zero => change Nat.Prime 7 ∧ 7 ≡ 1 [MOD 6]; decide
    | succ j => exact ⟨(hg (w j)).2.1,(hg (w j)).2.2.1⟩
  have hmin (j : ℕ) : 7 ≤ w j := hmono.monotone (Nat.zero_le j)
  refine ⟨w,hmono,fun j => ⟨hmin j,(hpr j).1⟩,?_⟩
  rintro i (_|j) hij
  · omega
  have hle := hmono.monotone (show i ≤ j by omega)
  have hlt := hmono hij
  let k := w (j+1) - w i
  have hk : w i + k = w (j+1) := by dsimp [k]; omega
  have h6 : 6 ∣ k := by
    have hi := (hpr i).2
    have hj := (hpr (j+1)).2
    unfold Nat.ModEq at hi hj
    omega
  have hsmall (t : ℕ) (ht : 2 ≤ t) (htq : t < w i) : ¬ (t+k).Prime := by
    have hb := (hg (w j)).2.2.2 (w i-t) (by omega) (by omega)
    rw [← hsucc] at hb
    rwa [show w (j+1)-(w i-t) = t+k by omega] at hb
  change 0 < k ∧ 6 ∣ k ∧ ¬ (k+5).Prime ∧ (w i+k).Prime ∧ _
  refine ⟨by omega,h6,?_,hk ▸ (hpr (j+1)).1,hsmall⟩
  rw [Nat.add_comm]
  exact hsmall 5 (by decide) (by have := hmin i; omega)

end PrimeGapStarts

namespace A7921Pair

theorem cycle_parameter {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hop : Odd p) (hoq : Odd q) (hek : Even k)
    (hpd : p ∣ k + q) (hqd : q ∣ k + p) :
    ∃ t : ℕ, 0 < t ∧ k + p + q = 2 * t * p * q := by
  have hp' : p ∣ k + p + q := by
    rw [show k + p + q = (k + q) + p by omega]
    exact dvd_add hpd (dvd_refl p)
  have hq' : q ∣ k + p + q := dvd_add hqd (dvd_refl q)
  have hpq : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
  have h2 : 2 ∣ k + p + q := by
    obtain ⟨a, ha⟩ := hek
    obtain ⟨b, hb⟩ := hop
    obtain ⟨c, hc⟩ := hoq
    exact ⟨a + b + c + 1, by omega⟩
  have hc : Nat.Coprime 2 (p * q) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have hd := Nat.prime_two.dvd_mul.mp h
    obtain ⟨a, ha⟩ := hop
    obtain ⟨b, hb⟩ := hoq
    omega
  obtain ⟨t, ht⟩ := hc.mul_dvd_of_dvd_of_dvd h2 (hpq.mul_dvd_of_dvd_of_dvd hp' hq')
  refine ⟨t, ?_, ht.trans (by ring)⟩
  by_contra! h
  have hz : t = 0 := by omega
  rw [hz, mul_zero] at ht
  exact hp.ne_zero (by omega)

theorem minFac_mul_eq_iff {q a : ℕ} (hq : q.Prime) (ha : 0 < a) :
    (q * a).minFac = q ↔ ∀ r : ℕ, r.Prime → r ∣ a → q ≤ r := by
  constructor
  · intro he r hr hd
    rw [← he]
    exact Nat.minFac_le_of_dvd hr.two_le (dvd_mul_of_dvd_right hd q)
  · intro h
    have hn : q * a ≠ 1 := by
      have hp := hq.two_le
      nlinarith
    apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q a))
    have hprime := Nat.minFac_prime hn
    rcases hprime.dvd_mul.mp (Nat.minFac_dvd (q * a)) with hd | hd
    · exact ((Nat.dvd_prime hq).mp hd |>.resolve_left hprime.ne_one).ge
    · exact h _ hprime hd

theorem two_cycle_iff {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hop : Odd p) (hoq : Odd q) (hek : Even k) :
    (k + p).minFac = q ∧ (k + q).minFac = p ↔
      ∃ t : ℕ, 0 < t ∧ k + p + q = 2 * t * p * q ∧
        k + p = q * (2 * t * p - 1) ∧ k + q = p * (2 * t * q - 1) ∧
        (∀ r : ℕ, r.Prime → r ∣ 2 * t * p - 1 → q ≤ r) ∧
        (∀ r : ℕ, r.Prime → r ∣ 2 * t * q - 1 → p ≤ r) := by
  have hpa (t : ℕ) (ht : 0 < t) : 0 < 2 * t * p - 1 := by
    have hp2 := hp.two_le
    have hh := Nat.mul_le_mul (show 1 ≤ 2 * t by omega) hp2
    omega
  have hqa (t : ℕ) (ht : 0 < t) : 0 < 2 * t * q - 1 := by
    have hq2 := hq.two_le
    have hh := Nat.mul_le_mul (show 1 ≤ 2 * t by omega) hq2
    omega
  constructor
  · rintro ⟨hf, hg⟩
    have hpd : p ∣ k + q := hg ▸ Nat.minFac_dvd (k + q)
    have hqd : q ∣ k + p := hf ▸ Nat.minFac_dvd (k + p)
    obtain ⟨t, ht, hs⟩ := cycle_parameter hp hq hne hop hoq hek hpd hqd
    have hkp : k + p = q * (2 * t * p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have h := hs.trans (show 2 * t * p * q = q * (2 * t * p) by ring)
      omega
    have hkq : k + q = p * (2 * t * q - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have h := hs.trans (show 2 * t * p * q = p * (2 * t * q) by ring)
      omega
    refine ⟨t, ht, hs, hkp, hkq, ?_, ?_⟩
    · exact (minFac_mul_eq_iff hq (hpa t ht)).mp (hkp ▸ hf)
    · exact (minFac_mul_eq_iff hp (hqa t ht)).mp (hkq ▸ hg)
  · rintro ⟨t, ht, _, hkp, hkq, hrf, hrg⟩
    rw [hkp, hkq]
    exact ⟨(minFac_mul_eq_iff hq (hpa t ht)).mpr hrf,
      (minFac_mul_eq_iff hp (hqa t ht)).mpr hrg⟩

end A7921Pair

open Function

theorem a7921_minFac_cycle (k : ℕ) (hk : 6 ≤ k) (h6 : 6 ∣ k)
    (h5 : ¬ (k + 5).Prime)
    (hc : ∀ q : ℕ, 7 ≤ q → q ≤ k + 1 → q.Prime → ¬ q ∣ k → ¬ (k + q).Prime) :
    let f := fun q : ℕ => (k + q).minFac
    let S := fun q : ℕ => q ≤ k + 1 ∧ q.Prime ∧ ¬ q ∣ k
    ∃ q t M : ℕ, S q ∧ 2 ≤ t ∧ (f^[t]) q = q ∧
      (∀ j : ℕ, 0 < j → j < t → (f^[j]) q ≠ q) ∧
      (∀ j : ℕ, j < t → S ((f^[j]) q) ∧ (f^[j]) q ≤ M) ∧
      (∃ j : ℕ, j < t ∧ (f^[j]) q = M) ∧ M ^ 2 ≤ k + M := by
  classical
  dsimp only
  let f := fun q : ℕ => (k + q).minFac
  let S := fun q : ℕ => q ≤ k + 1 ∧ q.Prime ∧ ¬ q ∣ k
  change ∃ q t M : ℕ, S q ∧ 2 ≤ t ∧ (f^[t]) q = q ∧
      (∀ j : ℕ, 0 < j → j < t → (f^[j]) q ≠ q) ∧
      (∀ j : ℕ, j < t → S ((f^[j]) q) ∧ (f^[j]) q ≤ M) ∧
      (∃ j : ℕ, j < t ∧ (f^[j]) q = M) ∧ M ^ 2 ≤ k + M
  have composite {q : ℕ} (hq : S q) : ¬ (k + q).Prime := by
    by_cases hq7 : 7 ≤ q
    · exact hc q hq7 hq.1 hq.2.1 hq.2.2
    · have hp := hq.2.1.two_le
      have hn2 : q ≠ 2 := fun h => hq.2.2 (h ▸ dvd_trans (by decide : 2 ∣ 6) h6)
      have hn3 : q ≠ 3 := fun h => hq.2.2 (h ▸ dvd_trans (by decide : 3 ∣ 6) h6)
      have hn4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq.2.1)
      have hn6 : q ≠ 6 := fun h => hq.2.2 (h ▸ h6)
      have : q = 5 := by omega
      simpa [this] using h5
  have divisor (q : ℕ) : f q ∣ k + q := Nat.minFac_dvd _
  have square {q : ℕ} (hq : S q) : f q ^ 2 ≤ k + q :=
    Nat.minFac_sq_le_self (by omega) (composite hq)
  have closed {q : ℕ} (hq : S q) : S (f q) := by
    have hp : (f q).Prime := Nat.minFac_prime (by omega)
    have hb : f q ≤ k + 1 := by
      have hb0 := hq.1
      have hs := square hq
      by_contra! hn
      nlinarith
    refine ⟨hb, hp, fun hd => ?_⟩
    have hdq : f q ∣ q := (Nat.dvd_add_iff_right hd).mpr (divisor q)
    have he : f q = q := ((Nat.dvd_prime hq.2.1).mp hdq).resolve_left hp.ne_one
    exact hq.2.2 (he ▸ hd)
  have nofix {q : ℕ} (hq : S q) : f q ≠ q := by
    intro he
    have hd : q ∣ k + q := by simpa only [he] using divisor q
    exact hq.2.2 ((Nat.dvd_add_iff_left (dvd_refl q)).mpr hd)
  let q0 := (k + 1).minFac
  have hq0 : S q0 := by
    have hp : q0.Prime := Nat.minFac_prime (by omega)
    refine ⟨Nat.minFac_le (by omega), hp, fun hd => ?_⟩
    have : q0 ∣ 1 := (Nat.dvd_add_iff_right hd).mpr (Nat.minFac_dvd (k + 1))
    exact hp.ne_one (Nat.dvd_one.mp this)
  have orbit {q : ℕ} (hq : S q) (n : ℕ) : S ((f^[n]) q) := by
    induction n with
    | zero => exact hq
    | succ n ih => rw [iterate_succ_apply']; exact closed ih
  let G (n : ℕ) : Fin (k + 2) := ⟨(f^[n]) q0, by have := (orbit hq0 n).1; omega⟩
  have repeatPt : ∃ i j : ℕ, i < j ∧ (f^[i]) q0 = (f^[j]) q0 := by
    obtain ⟨i, j, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite G
    have he' : (f^[i]) q0 = (f^[j]) q0 := congrArg Fin.val he
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i, j, h, he'⟩
    · exact ⟨j, i, h, he'.symm⟩
  obtain ⟨i, j, hij, he⟩ := repeatPt
  let q := (f^[i]) q0
  have hq : S q := orbit hq0 i
  have ex : ∃ t : ℕ, 0 < t ∧ (f^[t]) q = q := by
    refine ⟨j - i, by omega, ?_⟩
    rw [show q = (f^[i]) q0 from rfl, ← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact he.symm
  let t := Nat.find ex
  have ht : 0 < t ∧ (f^[t]) q = q := Nat.find_spec ex
  have ht2 : 2 ≤ t := by
    have htpos : 0 < t := ht.1
    by_contra! htlt
    have ht1 : t = 1 := by omega
    exact nofix hq (by have hh := ht.2; rw [ht1] at hh; simpa using hh)
  let C := (Finset.range t).image fun n => (f^[n]) q
  have hC : C.Nonempty := by
    refine ⟨q, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let M := C.max' hC
  have bound (j : ℕ) (hj : j < t) : (f^[j]) q ≤ M :=
    Finset.le_max' C _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  obtain ⟨m, hm, hM⟩ := Finset.mem_image.mp (Finset.max'_mem C hC)
  have hm' := Finset.mem_range.mp hm
  have pred : ∃ p : ℕ, p < t ∧ f ((f^[p]) q) = M := by
    cases m with
    | zero =>
      refine ⟨t - 1, by omega, ?_⟩
      rw [← iterate_succ_apply' f (t - 1) q, show (t - 1).succ = t by omega, ht.2]
      exact hM
    | succ p =>
      exact ⟨p, by omega, (iterate_succ_apply' f p q).symm.trans hM⟩
  obtain ⟨p, hp, hpM⟩ := pred
  have hsq := square (orbit hq p)
  rw [hpM] at hsq
  refine ⟨q, t, M, hq, ht2, ht.2, ?_, fun n hn => ⟨orbit hq n, bound n hn⟩,
    ⟨m, hm', hM⟩, le_trans hsq (Nat.add_le_add_left (bound p hp) k)⟩
  exact fun n hn hnlt hnEq => (not_lt_of_ge (Nat.find_min' ex ⟨hn, hnEq⟩)) hnlt

namespace OMA.R_oeis_a007921_R1_H1_R1

/-- A two-cycle forces the explicit parameterization below. The cofactor
restrictions express that the indicated divisors really are the least ones. -/
def H1 : Prop := ∀ k p q t : ℕ, 6 ≤ k → 6 ∣ k → ¬ (k+5).Prime →
    (∀ s : ℕ, 7 ≤ s → s ≤ k+1 → s.Prime → ¬ s ∣ k → ¬ (k+s).Prime) →
    p.Prime → q.Prime → p ≠ q → 0 < t → k+p+q = 2*t*p*q →
    (∀ r : ℕ, r.Prime → r ∣ 2*t*p-1 → q ≤ r) →
    (∀ r : ℕ, r.Prime → r ∣ 2*t*q-1 → p ≤ r) →
    ∃ s > k+1, s.Prime ∧ (s+k).Prime

/-- A longer cycle is simple, has length at least three and lies within
the square-root bound on its largest prime. -/
def H2 : Prop := ∀ k p t M : ℕ, 6 ≤ k → 6 ∣ k → ¬ (k+5).Prime →
    (∀ s : ℕ, 7 ≤ s → s ≤ k+1 → s.Prime → ¬ s ∣ k → ¬ (k+s).Prime) →
    let f := fun q : ℕ => (k+q).minFac
    3 ≤ t → M^2 ≤ k+M → (f^[t]) p = p →
    (∀ j : ℕ, 0 < j → j < t → (f^[j]) p ≠ p) →
    (∀ j : ℕ, j < t → ((f^[j]) p).Prime ∧ ¬ (f^[j]) p ∣ k ∧ (f^[j]) p ≤ M) →
    (∃ j : ℕ, j < t ∧ (f^[j]) p = M) →
    ∃ s > k+1, s.Prime ∧ (s+k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007921_R1.H1 := by
  intro two longer k hk he hd h5
  have h6 : 6 ∣ k := by obtain ⟨a,ha⟩ := he; omega
  have hk6 : 6 ≤ k := Nat.le_of_dvd hk h6
  by_cases hs : ∃ s : ℕ, 7 ≤ s ∧ s ≤ k+1 ∧ s.Prime ∧ ¬ s ∣ k ∧ (k+s).Prime
  · obtain ⟨s,hs,_,hp,_,hpk⟩ := hs
    exact ⟨s,hs,hp,by rwa [Nat.add_comm]⟩
  have hc : ∀ s : ℕ, 7 ≤ s → s ≤ k+1 → s.Prime → ¬ s ∣ k → ¬ (k+s).Prime :=
    fun s h7 hb hp hnd hf => hs ⟨s,h7,hb,hp,hnd,hf⟩
  let f := fun q : ℕ => (k+q).minFac
  obtain ⟨p,t,M,hp,ht,hloop,hmin,horbit,hatt,hM⟩ := a7921_minFac_cycle k hk6 h6 h5 hc
  change (f^[t]) p = p at hloop
  have finish (h : ∃ s > k+1, s.Prime ∧ (s+k).Prime) :
      ∃ s : ℕ, 7 ≤ s ∧ s.Prime ∧ (s+k).Prime := by
    obtain ⟨s,hs,hsp,hsk⟩ := h
    exact ⟨s,by omega,hsp,hsk⟩
  apply finish
  by_cases ht2 : t = 2
  · subst t
    let q := f p
    have hq := (horbit 1 (by decide)).1
    change q ≤ k+1 ∧ q.Prime ∧ ¬ q ∣ k at hq
    have hne : p ≠ q := (hmin 1 (by decide) (by decide)).symm
    have ho {r : ℕ} (hr : r.Prime) (hn : ¬ r ∣ k) : Odd r :=
      hr.odd_of_ne_two (fun h => hn (h ▸ dvd_trans (by decide : 2 ∣ 6) h6))
    have hboth : (k+p).minFac = q ∧ (k+q).minFac = p :=
      ⟨rfl, by simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hloop⟩
    obtain ⟨u,hu,hsum,_,_,hrough,hrough'⟩ :=
      (A7921Pair.two_cycle_iff hp.2.1 hq.2.1 hne (ho hp.2.1 hp.2.2) (ho hq.2.1 hq.2.2) he).mp hboth
    exact two k p q u hk6 h6 h5 hc hp.2.1 hq.2.1 hne hu hsum hrough hrough'
  · apply longer k p t M hk6 h6 h5 hc (by omega) hM hloop hmin _ hatt
    intro j hj
    obtain ⟨hjS,hjM⟩ := horbit j hj
    exact ⟨hjS.2.1,hjS.2.2,hjM⟩

end OMA.R_oeis_a007921_R1_H1_R1
