import FormalConjectures.Wikipedia.BalancedPrimes

/-!
# A conditional reduction for balanced primes of every positive order

Choose a common step and a residue class which covers the integers between
successive marked offsets. A restricted form of Dickson's conjecture then
produces intervals whose primes are exactly the marked progression. We recover
their consecutive prime indices before summing pairs around the center.

Credit: @perturbedmuffin
-/
namespace OMA.R_BalancedPrimes_balanced_primes_order_R1

open Finset

/-- A residue class blocks every unmarked offset while preserving local admissibility
of all the marked linear forms. -/
def H1 : Prop := ∀ s : ℕ, ∃ d M r : ℕ, 0 < d ∧ 0 < M ∧
    (∀ h ≤ s*d, ¬ d ∣ h → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ r+h ∧ q ≤ r) ∧
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d)

/-- Dickson's conjecture restricted to parallel linear forms in arithmetic progression. -/
def H2 : Prop := ∀ s d M r : ℕ, 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d) →
    ∀ B : ℕ, ∃ t ≥ B, ∀ j ≤ s, (M*t+r+j*d).Prime

lemma isolated_windows (h1 : H1) (h2 : H2) :
    ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ a d : ℕ, B ≤ a ∧ 0 < d ∧
      (∀ j ≤ 2*k, (a+j*d).Prime) ∧
      (∀ x : ℕ, a ≤ x → x ≤ a+2*k*d → x.Prime → ∃ j ≤ 2*k, x = a+j*d) := by
  intro k _ B
  obtain ⟨d, M, r, hd, hM, hblock, hadm⟩ := h1 (2*k)
  obtain ⟨t, ht, hprime⟩ := h2 (2*k) d M r hd hM hadm (B+1)
  have hMt : t ≤ M*t := Nat.le_mul_of_pos_left _ hM
  refine ⟨M*t+r, d, by omega, hd, hprime, ?_⟩
  intro x hxlo hxhi hxp
  let h := x-(M*t+r)
  have hx : x = M*t+r+h := by dsimp [h]; omega
  have hle : h ≤ 2*k*d := by omega
  by_cases hdiv : d ∣ h
  · obtain ⟨j,hj⟩ := hdiv
    rw [Nat.mul_comm] at hj
    have hjle : j ≤ 2*k := (Nat.mul_le_mul_right_iff hd).mp (show j*d ≤ 2*k*d by omega)
    exact ⟨j,hjle,by omega⟩
  · obtain ⟨q,hq,hqM,hqr,hqb⟩ := hblock h hle hdiv
    have hqx : q ∣ x := by
      rw [hx, Nat.add_assoc]
      exact dvd_add (dvd_mul_of_dvd_left hqM t) hqr
    have he := (Nat.dvd_prime hxp).mp hqx
    have := hq.two_le
    omega

lemma indices_of_isolated_prime_window {a d L : ℕ} (hd : 0 < d)
    (hp : ∀ j ≤ L, (a+j*d).Prime)
    (hiso : ∀ x, a ≤ x → x ≤ a+L*d → x.Prime → ∃ j ≤ L, x = a+j*d) :
    ∃ t : ℕ, ∀ j ≤ L, Nat.nth Prime (t+j) = a+j*d := by
  have hinf : (Set.ofPred (Prime : ℕ → Prop)).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ h => Nat.prime_iff.mp h)
  have hs := Nat.nth_strictMono hinf
  have ha : a.Prime := by simpa using hp 0 (Nat.zero_le _)
  obtain ⟨t,ht⟩ := Nat.subset_range_nth (show a ∈ Set.ofPred (Prime : ℕ → Prop) from Nat.prime_iff.mp ha)
  refine ⟨t, ?_⟩
  intro j hj
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    have hprev := ih (show j ≤ L by omega)
    have pnext := Nat.prime_iff.mp (hp (j+1) hj)
    have hstrict : a+j*d < a+(j+1)*d := by rw [Nat.add_mul, one_mul]; omega
    have hup : Nat.nth Prime (t+j+1) ≤ a+(j+1)*d := by
      by_contra! hgt
      have h := Nat.le_nth_of_lt_nth_succ hgt pnext
      omega
    have hlow : a+j*d < Nat.nth Prime (t+j+1) := hprev ▸ hs (Nat.lt_succ_self (t+j))
    have hL := Nat.mul_le_mul_right d hj
    have hx := Nat.prime_iff.mpr (Nat.nth_mem_of_infinite hinf (t+j+1))
    obtain ⟨u,hu,he⟩ := hiso _ (by omega) (by omega) hx
    have hju : j+1 ≤ u := by
      by_contra! h
      have := Nat.mul_le_mul_right d (show u ≤ j by omega)
      omega
    have huval := Nat.mul_le_mul_right d hju
    change Nat.nth Prime (t+j+1) = _
    omega

lemma balanced_order_of_prime_windows
    (hwin : ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ a d : ℕ, B ≤ a ∧ 0 < d ∧
      (∀ j ≤ 2*k, (a+j*d).Prime) ∧
      (∀ x, a ≤ x → x ≤ a+2*k*d → x.Prime → ∃ j ≤ 2*k, x=a+j*d)) :
    type_of% @BalancedPrimes.balanced_primes_order := by
  intro k hk
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨a,d,hB,hd,hp,hiso⟩ := hwin k hk (Nat.nth Prime B+1)
  obtain ⟨t,ht⟩ := indices_of_isolated_prime_window hd hp hiso
  have hzero : Nat.nth Prime t = a := by simpa using ht 0 (Nat.zero_le _)
  have hcenter := ht k (show k ≤ 2*k by omega)
  have hinf : (Set.ofPred (Prime : ℕ → Prop)).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ h => Nat.prime_iff.mp h)
  have hBt : B < t := (Nat.nth_strictMono hinf).lt_iff_lt.mp (by omega)
  refine ⟨t+k, ⟨by omega, ?_⟩, by omega⟩
  have hpair (i : ℕ) (hi : i ∈ Finset.Ioc 0 k) :
      Nat.nth Prime (t+k-i) + Nat.nth Prime (t+k+i) = 2*(a+k*d) := by
    have hik := (Finset.mem_Ioc.mp hi).2
    rw [show t+k-i=t+(k-i) by omega, show t+k+i=t+(k+i) by omega,
        ht (k-i) (by omega), ht (k+i) (by omega)]
    have hm : (k-i)*d+i*d = k*d := by rw [← Nat.add_mul, Nat.sub_add_cancel hik]
    nlinarith
  rw [hcenter, Finset.sum_congr rfl hpair]
  simp [nsmul_eq_mul, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

theorem main : H1 → H2 → type_of% @BalancedPrimes.balanced_primes_order :=
  fun h1 h2 => balanced_order_of_prime_windows (isolated_windows h1 h2)

end OMA.R_BalancedPrimes_balanced_primes_order_R1
