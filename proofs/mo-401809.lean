import OMAStatements.S_mo_401809

/-!
Proof.
1. If `f` is proto-prime in `S` and every `s ∈ S` with `s > 1` had `minFac s ≤ B`, then
   `i ↦ minFac (f i)` would inject `{2, …, B+2}` (where `f i ≥ i ≥ 2`) into `{2, …, B}`, since
   pairwise coprime values cannot share a smallest prime factor. Conversely, choosing
   `f (n+1) ∈ S` with `minFac (f (n+1)) > f n` gives a strictly increasing sequence whose terms
   are pairwise coprime (every prime factor of a later term exceeds every earlier term).
2. Squares of distinct primes are pairwise coprime and lie in the set.
3. A prime is never a square.
4. `p ↦ p²` is a bijection from the primes `≤ ⌊√X⌋` onto the prime squares `≤ X`.
5. With `y = √X` and `log y = log X / 2`, Chebyshev's bounds in Mathlib
   (`Chebyshev.pi_ge'`, `Chebyshev.eventually_primeCounting_le` with `ε = 1`) give the two bounds.
-/

namespace OMA.S_mo_401809

open Filter

theorem part1 (S : Set ℕ) : (∃ f, ProtoPrime S f) ↔
    ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac := by
  constructor
  · rintro ⟨f, hmono, hS, hcop⟩ B
    by_contra hcon
    push Not at hcon
    have hge : ∀ i, i ≤ f i := hmono.id_le
    have hinj : Set.InjOn (fun i => (f i).minFac) (Finset.Ico 2 (B + 3) : Set ℕ) := by
      intro i hi j hj hij
      by_contra hne
      have hi2 : 1 < f i := by
        have := hge i; simp only [Finset.coe_Ico, Set.mem_Ico] at hi; omega
      have hp := Nat.minFac_prime (show f i ≠ 1 by omega)
      have h1 : (f i).minFac ∣ f i := Nat.minFac_dvd _
      have h2 : (f i).minFac ∣ f j := by
        have : (f j).minFac ∣ f j := Nat.minFac_dvd _
        simp only at hij; rwa [hij]
      exact absurd hp (by
        have hc := hcop hne
        have : (f i).minFac ∣ Nat.gcd (f i) (f j) := Nat.dvd_gcd h1 h2
        rw [hc] at this
        exact fun hp' => hp'.one_lt.ne' (Nat.dvd_one.1 this))
    have hmaps : Set.MapsTo (fun i => (f i).minFac) (Finset.Ico 2 (B + 3) : Set ℕ)
        (Finset.Icc 2 B : Set ℕ) := by
      intro i hi
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi
      have hi2 : 1 < f i := by have := hge i; omega
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨(Nat.minFac_prime (by omega)).two_le, hcon _ (hS i) hi2⟩
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simp at this
    omega
  · intro h
    choose c hcS hc1 hcB using h
    let f : ℕ → ℕ := fun n => Nat.rec (c 0) (fun _ prev => c prev) n
    have hf0 : f 0 = c 0 := rfl
    have hfs : ∀ n, f (n + 1) = c (f n) := fun n => rfl
    have hpos : ∀ n, 1 < f n := by
      intro n; cases n with
      | zero => exact hc1 0
      | succ n => rw [hfs]; exact hc1 _
    have hlt : ∀ n, f n < (f (n + 1)).minFac := by intro n; rw [hfs]; exact hcB _
    have hmono : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact lt_of_lt_of_le (hlt n) (Nat.minFac_le (by have := hpos (n + 1); omega))
    refine ⟨f, hmono, fun i => ?_, ?_⟩
    · cases i with
      | zero => exact hcS 0
      | succ n => rw [hfs]; exact hcS _
    · have key : ∀ i j, i < j → Nat.Coprime (f i) (f j) := by
        intro i j hij
        apply Nat.coprime_of_dvd
        intro k hk hki hkj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h1 : (f (j' + 1)).minFac ≤ k :=
          Nat.minFac_le_of_dvd hk.two_le hkj
        have h2 : f i ≤ f j' := hmono.monotone (by omega)
        have h3 : k ≤ f i := Nat.le_of_dvd (by have := hpos i; omega) hki
        have := hlt j'
        omega
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm

end OMA.S_mo_401809

namespace OMA.S_mo_401809

theorem part2 : ProtoPrime squaresAndSuccessors primeSquare := by
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun a b hab => ?_, fun i => ⟨Nat.nth Nat.Prime i, Or.inl rfl⟩, fun i j hij => ?_⟩
  · unfold primeSquare
    exact Nat.pow_lt_pow_left (hsm hab) (by norm_num)
  · unfold primeSquare
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)]
    exact hsm.injective.ne hij

theorem part3 (p : ℕ) (hp : p.Prime) :
    p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n ^ 2 + 1 := by
  constructor
  · rintro ⟨n, h | h⟩
    · exfalso
      rw [h, pow_two, Nat.prime_mul_iff] at hp
      rcases hp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> exact Nat.not_prime_one h1
    · exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨n, Or.inr h⟩

theorem part4 (X : ℕ) : countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting := by
  classical
  unfold countUpTo Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  symm
  apply Finset.card_bij (fun p _ => p ^ 2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨by have := Nat.le_sqrt'.1 (show p ≤ X.sqrt by omega); omega, ?_⟩
    exact ⟨Nat.count Nat.Prime p, by unfold primeSquare; rw [Nat.nth_count hp.2]⟩
  · intro a _ b _ h
    exact Nat.pow_left_injective (by norm_num) h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmX, i, rfl⟩ := hm
    refine ⟨Nat.nth Nat.Prime i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_nth_prime i⟩
    have := Nat.le_sqrt'.2 (show (Nat.nth Nat.Prime i) ^ 2 ≤ X by unfold primeSquare at hmX; omega)
    omega

end OMA.S_mo_401809

namespace OMA.S_mo_401809

open Filter Real

theorem lower_y : ∀ᶠ y : ℝ in atTop,
    log 2 * y / (2 * log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  have hc : 0 < log 2 / 8 := by positivity
  have h1 := (Real.isLittleO_log_id_atTop.bound hc)
  have h2 : ∀ᶠ y : ℝ in atTop, ‖log (y + 2)‖ ≤ log 2 / 8 * ‖y + 2‖ :=
    (tendsto_atTop_add_const_right _ 2 tendsto_id).eventually h1
  filter_upwards [h2, eventually_ge_atTop (4 : ℝ)] with y hy hy4
  have hl2 : 0 < log 2 := by positivity
  have hly : 0 < log y := Real.log_pos (by linarith)
  have hb := Chebyshev.pi_ge' (x := y) (by linarith)
  refine le_trans ?_ hb
  rw [show log 2 * y / (2 * log y) = (log 2 * y / 2) / log y by ring]
  apply div_le_div_of_nonneg_right _ hly.le
  have hlog : log (y + 2) ≤ log 2 / 8 * (y + 2) := by
    have := le_abs_self (log (y + 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < y + 2)] at hy
    linarith
  nlinarith

theorem part5 : ∀ᶠ X : ℕ in atTop,
    Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
    (countUpTo (Set.range primeSquare) X : ℝ) ≤
      (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X) := by
  have ht : Tendsto (fun X : ℕ => √(X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually lower_y,
    ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    eventually_ge_atTop 2] with X h1 h2 hX
  rw [part4, ← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlX : 0 < log (X : ℝ) := Real.log_pos (by linarith)
  have hls : log √(X : ℝ) = log X / 2 := Real.log_sqrt (by positivity)
  rw [hls] at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) h1
    field_simp
  · refine le_trans h2 (le_of_eq ?_)
    field_simp

end OMA.S_mo_401809

open OMA.S_mo_401809 in
theorem OMA.solution : type_of% @OMA.S_mo_401809.main := by
  exact ⟨part1, part2, part3, part4, part5⟩
