import OMAReductions.R_oeis_a001223_R1
import Mathlib

namespace OMA.A001223H2

open Finset

/-- Distinct large primes indexed by the omitted offsets. -/
noncomputable def P (N h : ℕ) : ℕ := Nat.nth Nat.Prime (N + h)

lemma P_prime (N h : ℕ) : (P N h).Prime := Nat.prime_nth_prime _

lemma P_ge (N h : ℕ) : N + h < P N h := by
  have := Nat.add_two_le_nth_prime (N + h)
  unfold P
  omega

lemma P_inj (N : ℕ) {h₁ h₂ : ℕ} (e : P N h₁ = P N h₂) : h₁ = h₂ := by
  have := Nat.nth_injective Nat.infinite_setOfPred_prime e
  omega

/-- A product of distinct primes is only divisible by those primes. -/
lemma prime_dvd_prod {p N : ℕ} {H : Finset ℕ} (hp : p.Prime) (hd : p ∣ ∏ h ∈ H, P N h) :
    ∃ h ∈ H, p = P N h := by
  obtain ⟨h, hh, hdh⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  exact ⟨h, hh, (Nat.prime_dvd_prime_iff_eq hp (P_prime N h)).mp hdh⟩

lemma le_prod {N h : ℕ} {H : Finset ℕ} (hh : h ∈ H) : P N h ≤ ∏ k ∈ H, P N k := by
  apply Nat.le_of_dvd
  · exact Finset.prod_pos (fun k _ => (P_prime N k).pos)
  · exact Finset.dvd_prod_of_mem _ hh

/-- Pigeonhole: if `p` does not divide `A` and `p > m + 1`, some residue class
avoids all `m + 1` forms. -/
lemma exists_good_t {p A b m : ℕ} (f : ℕ → ℕ) (hp : p.Prime) (hpA : ¬ p ∣ A)
    (hpm : m + 1 < p) : ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ A*t + b + f i := by
  by_contra! hall
  choose g hg using hall
  have hcop : Nat.gcd p A = 1 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpA)).symm
  have inj : Set.InjOn g (range p : Finset ℕ) := by
    intro t₁ ht₁ t₂ ht₂ e
    have h₁ := (hg t₁).2
    have h₂ := (hg t₂).2
    rw [e] at h₁
    have m₁ : A*t₁ + (b + f (g t₂)) ≡ 0 [MOD p] := by
      rw [← add_assoc]; exact Nat.modEq_zero_iff_dvd.mpr h₁
    have m₂ : A*t₂ + (b + f (g t₂)) ≡ 0 [MOD p] := by
      rw [← add_assoc]; exact Nat.modEq_zero_iff_dvd.mpr h₂
    have m₃ : A*t₁ ≡ A*t₂ [MOD p] := Nat.ModEq.add_right_cancel' _ (m₁.trans m₂.symm)
    have m₄ := Nat.ModEq.cancel_left_of_coprime hcop m₃
    have l₁ : t₁ < p := Finset.mem_range.mp ht₁
    have l₂ : t₂ < p := Finset.mem_range.mp ht₂
    unfold Nat.ModEq at m₄
    rwa [Nat.mod_eq_of_lt l₁, Nat.mod_eq_of_lt l₂] at m₄
  have maps : Set.MapsTo g (range p : Finset ℕ) (range (m+1) : Finset ℕ) := by
    intro t _
    simpa [Nat.lt_succ_iff] using (hg t).1
  have := Finset.card_le_card_of_injOn g maps inj
  simp at this
  omega

end OMA.A001223H2

open Finset OMA.A001223H2

/-- CRT construction: one large prime per omitted offset. -/
theorem OMA.solution : OMA.R_oeis_a001223_R1.H2 := by
  intro m f hf hf0 hdvd
  let N := f m + m + 2
  let H := (range (f m + 1)).filter (fun h => ∀ i ≤ m, h ≠ f i)
  let A := ∏ h ∈ H, P N h
  have hs : ∀ h ∈ H, P N h ≠ 0 := fun h _ => (P_prime N h).ne_zero
  have pp : Set.Pairwise (H : Set ℕ) (Function.onFun Nat.Coprime (P N)) := by
    intro h₁ _ h₂ _ hne
    exact (Nat.coprime_primes (P_prime N h₁) (P_prime N h₂)).mpr (fun e => hne (P_inj N e))
  obtain ⟨b₀, hb₀⟩ := Nat.chineseRemainderOfFinset (fun h => P N h - h) (P N) H hs pp
  have hApos : 0 < A := Finset.prod_pos (fun k _ => (P_prime N k).pos)
  -- each omitted offset gets its prime
  have kill : ∀ h ∈ H, P N h ∣ b₀ + h := by
    intro h hh
    have hlt : h < P N h := by have := P_ge N h; omega
    have c := (hb₀ h hh).add_right h
    rw [Nat.sub_add_cancel hlt.le] at c
    exact (Nat.modEq_zero_iff_dvd.mp (c.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
  refine ⟨A, b₀ + 2*A, hApos, ?_, ?_⟩
  · intro p hp
    by_cases hpA : p ∣ A
    · obtain ⟨h, hh, rfl⟩ := prime_dvd_prod hp hpA
      refine ⟨0, fun i hi hdiv => ?_⟩
      have hH := (Finset.mem_filter.mp hh)
      have hhle : h ≤ f m := by have := Finset.mem_range.mp hH.1; omega
      have hfi : f i ≤ f m := hf.monotone hi
      have hPh : f m < P N h := by have := P_ge N h; omega
      have d1 : P N h ∣ b₀ + f i := by
        have : P N h ∣ 2*A := dvd_mul_of_dvd_right hpA 2
        have e : A*0 + (b₀ + 2*A) + f i = (b₀ + f i) + 2*A := by ring
        rw [e] at hdiv
        exact (Nat.dvd_add_left this).mp hdiv
      have d2 := kill h hh
      have c : b₀ + f i ≡ b₀ + h [MOD P N h] :=
        (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
      have c2 := Nat.ModEq.add_left_cancel' b₀ c
      unfold Nat.ModEq at c2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c2
      exact hH.2 i hi c2.symm
    · by_cases hpm : p ≤ m + 1
      · have hpf : ∀ i ≤ m, p ∣ f i := fun i hi =>
          dvd_trans (Nat.dvd_factorial hp.pos hpm) (hdvd i hi)
        by_cases hb : p ∣ b₀ + 2*A
        · refine ⟨1, fun i hi hdiv => hpA ?_⟩
          have : p ∣ A*1 + (b₀ + 2*A) := (Nat.dvd_add_left (hpf i hi)).mp hdiv
          rw [mul_one] at this
          exact (Nat.dvd_add_left hb).mp this
        · refine ⟨0, fun i hi hdiv => hb ?_⟩
          rw [mul_zero, zero_add] at hdiv
          exact (Nat.dvd_add_left (hpf i hi)).mp hdiv
      · exact exists_good_t f hp hpA (by omega)
  · intro t h hh hne hprime
    have hH : h ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hd : P N h ∣ A*t + (b₀ + 2*A) + h := by
      have e : A*t + (b₀ + 2*A) + h = (b₀ + h) + A*(t+2) := by ring
      rw [e]
      exact dvd_add (kill h hH) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hH) _)
    have hle := le_prod (N := N) hH
    have hgt : P N h < A*t + (b₀ + 2*A) + h := by
      have := (P_prime N h).two_le
      change P N h ≤ A at hle
      nlinarith
    rcases hprime.eq_one_or_self_of_dvd _ hd with e | e
    · exact (P_prime N h).one_lt.ne' e
    · omega
