import OMAStatements.S_oeis_a242483

/-! Jaroslav Krizek's OEIS entries A242481 and A242482 identify the link with
odd multiply-perfect numbers. We prove the link in both directions. The two
remaining questions concern odd perfect numbers and odd higher multiples.
Credit: @Venkat-RJ. -/
namespace OMA.R_oeis_a242483_R2
open OMA.S_oeis_a242483

private theorem partition_sum {n : ℕ} (hn : 0 < n) :
    sigma n + antisigma n = n*(n+1)/2 := by
  have divs : (Finset.range (n+1)).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, hn.ne'⟩
    · exact fun h => ⟨by have := Nat.le_of_dvd hn h.1; omega, h.1⟩
  have nondivs : (Finset.range (n+1)).filter (fun d => ¬ d ∣ n) =
      (Finset.range n).filter (fun d => ¬ d ∣ n) := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1)) (fun d => d ∣ n) (fun d => d)
  rw [divs, nondivs, Finset.sum_range_id] at hs
  simpa [sigma, antisigma, Nat.mul_comm] using hs

private theorem twice {n : ℕ} : 2*(n*(n+1)/2) = n*(n+1) := by
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private theorem triangular_dvd {n : ℕ} (hn : 0 < n) :
    n ∣ n*(n+1)/2 ↔ Odd n := by
  constructor
  · rintro ⟨k,hk⟩
    have h := twice (n := n)
    rw [hk] at h
    have hc : n*(2*k) = n*(n+1) := by linear_combination h
    have := Nat.eq_of_mul_eq_mul_left hn hc
    exact ⟨k-1, by omega⟩
  · rintro ⟨k,hk⟩
    refine ⟨k+1, ?_⟩
    have hx : n*(n+1) = (n*(k+1))*2 := by rw [hk]; ring
    rw [hx, Nat.mul_div_cancel _ (by decide)]

private theorem v_cases {n : ℕ} (hn : 0 < n) :
    (v n = 0 ↔ Odd n ∧ n ∣ sigma n) ∧ v n < 3 := by
  let t := n*(n+1)/2
  let u := t%n + sigma n%n + antisigma n%n
  have ht : t = sigma n + antisigma n := (partition_sum hn).symm
  have hm : u%n = 0 := by
    calc
      u%n = ((t%n + sigma n%n)%n + antisigma n%n)%n := (Nat.mod_add_mod _ _ _).symm
      _ = ((t+sigma n)%n + antisigma n%n)%n := by rw [← Nat.add_mod t (sigma n) n]
      _ = (t+sigma n+antisigma n)%n := (Nat.add_mod _ _ _).symm
      _ = 0 := by rw [Nat.add_assoc, ← ht, ← Nat.two_mul, twice, Nat.mul_mod_right]
  have heq : n*(v n) = u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  have h0 := Nat.mod_lt t hn
  have h1 := Nat.mod_lt (sigma n) hn
  have h2 := Nat.mod_lt (antisigma n) hn
  have bound : u < n*3 := by dsimp only [u]; omega
  constructor
  · constructor
    · intro hv
      rw [hv, Nat.mul_zero] at heq
      dsimp only [u] at heq
      have ht0 : t%n = 0 := by omega
      have hs0 : sigma n%n = 0 := by omega
      exact ⟨(triangular_dvd hn).1 (Nat.dvd_of_mod_eq_zero ht0), Nat.dvd_of_mod_eq_zero hs0⟩
    · rintro ⟨ho,hs⟩
      have htd : n ∣ t := (triangular_dvd hn).2 ho
      rw [ht] at htd
      have ha := (Nat.dvd_add_iff_right hs).mpr htd
      simp [v, Nat.mod_eq_zero_of_dvd ((triangular_dvd hn).2 ho),
        Nat.mod_eq_zero_of_dvd hs, Nat.mod_eq_zero_of_dvd ha]
  · exact (Nat.mul_lt_mul_left hn).mp (heq ▸ bound)

private theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < sigma n := by
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hsub (by intros; omega)
  rw [Finset.sum_pair (by omega : 1 ≠ n)] at hle
  unfold sigma
  omega

def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → sigma n ≠ 2*n
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∀ k : ℕ, 3 ≤ k → sigma n ≠ n*k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242483.main := by
  intro hperfect hhigher n hn
  by_cases h1 : n = 1
  · subst n; decide +kernel
  obtain ⟨hz,hb⟩ := v_cases hn
  have hv : v n ≠ 0 := by
    intro h
    obtain ⟨ho,k,hk⟩ := hz.1 h
    have gt := sigma_gt (by omega : 1 < n)
    have hk2 : 2 ≤ k := by
      by_contra! small
      interval_cases k <;> simp_all
    rcases Nat.eq_or_lt_of_le hk2 with h | h
    · subst k; exact hperfect n (by omega) ho (by simpa [Nat.mul_comm] using hk)
    · exact hhigher n (by omega) ho k h hk
  omega

theorem no_odd_multiperfect (h : type_of% @OMA.S_oeis_a242483.main) :
    ∀ n : ℕ, 1 < n → Odd n → ¬ n ∣ sigma n := by
  intro n hn ho hd
  have hz := (v_cases (by omega : 0 < n)).1.2 ⟨ho, hd⟩
  have := h n (by omega)
  omega

end OMA.R_oeis_a242483_R2
