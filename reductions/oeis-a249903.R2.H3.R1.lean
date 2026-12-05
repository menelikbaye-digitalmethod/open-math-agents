import OMAReductions.R_oeis_a249903_R2

/-! A simultaneous period-30 sieve for A249903. The modulus 62062 is
2·7·11·13·31. Double it before comparing the geometric sums, because
division by two need not preserve congruence at the original modulus.
Only residues 0 and 12 survive. Surviving the sieve is a necessary test.
Source: https://oeis.org/A249903 -/
namespace OMA.R_oeis_a249903_R2_H3_R1
open ArithmeticFunction

def H1 : Prop :=
  ∀ t : ℕ, 0 < t → let x := 3^(30*t)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

def H2 : Prop :=
  ∀ t : ℕ, let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

theorem power_period {b L M : ℕ} (cycle : b^L ≡ 1 [MOD M]) (a : ℕ) :
    b^a ≡ b^(a%L) [MOD M] := by
  calc
    b^a = b^(a%L)*(b^L)^(a/L) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b^(a%L)*1^(a/L) [MOD M] := (cycle.pow _).mul_left _
    _ = _ := by simp

private theorem rep (a : ℕ) : 2 * sigma 1 (3^a) + 1 = 3*3^a := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [pow_succ 3 k]

private theorem big_coprime {n : ℕ} (hp : n.Prime) (hn : 31 < n) : n.Coprime 62062 := by
  change n.Coprime (2*7*11*13*31)
  simp only [Nat.coprime_mul_iff_right]
  have aux (d : ℕ) (hd : d ≤ 31) (hdpos : 0 < d) : n.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hdpos h; omega)
  exact ⟨⟨⟨⟨aux 2 (by decide) (by decide),aux 7 (by decide) (by decide)⟩,
    aux 11 (by decide) (by decide)⟩,aux 13 (by decide) (by decide)⟩,aux 31 (by decide) (by decide)⟩

theorem sieve (a : ℕ) (ha : 3 ≤ a) (lo : (2*3^a-1).Prime) (hi : (2*3^a+1).Prime)
    (hs : (sigma 1 (3^a)).Prime) : a%30=0 ∨ a%30=12 := by
  let r := a%30
  have hc : 3^a ≡ 3^r [MOD 124124] := power_period (by decide : 3^30 ≡ 1 [MOD 124124]) a
  have h := hc.of_dvd (by decide : 62062 ∣ 124124)
  have hp : 0 < 3^r := by positivity
  have hbig : 27 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hre := rep a
  have hrr := rep r
  have h₁ : 2*3^a-1 ≡ 2*3^r-1 [MOD 62062] :=
    Nat.ModEq.add_right_cancel' 1 (by
      simpa only [show 2*3^a-1+1=2*3^a by omega,show 2*3^r-1+1=2*3^r by omega] using h.mul_left 2)
  have h₂ := (h.mul_left 2).add_right 1
  have h₃ : sigma 1 (3^a) ≡ sigma 1 (3^r) [MOD 62062] :=
    Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (Nat.ModEq.add_right_cancel' 1 (by
      rw [hre,hrr]; exact hc.mul_left 3))
  have fact : ∀ i : Fin 30, let z := 3^i.val
    (2*z-1).Coprime 62062 → (2*z+1).Coprime 62062 → ((3*z-1)/2).Coprime 62062 →
    i.val=0 ∨ i.val=12 := by decide
  have rr := fact ⟨r,Nat.mod_lt _ (by decide)⟩
  have hdiv : (3*3^r-1)/2 = sigma 1 (3^r) := by omega
  apply rr
  · exact h₁.gcd_eq.symm.trans (big_coprime lo (by omega))
  · exact h₂.gcd_eq.symm.trans (big_coprime hi (by omega))
  · rw [hdiv]; exact h₃.gcd_eq.symm.trans (big_coprime hs (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a249903_R2.H3 := by
  intro h₁ h₂ a ha ⟨hl,hr,hs⟩
  have eq := rep a
  have hrep : ((3*3^a-1)/2).Prime := by rwa [show (3*3^a-1)/2=sigma 1 (3^a) by omega]
  have h := Nat.mod_add_div a 30
  rcases sieve a ha hl hr hs with h0|h12
  · have he : 30*(a/30)=a := by omega
    have hh := h₁ (a/30) (by omega)
    dsimp only at hh; rw [he] at hh
    exact hh ⟨hl,hr,hrep⟩
  · have he : 30*(a/30)+12=a := by omega
    have hh := h₂ (a/30)
    dsimp only at hh; rw [he] at hh
    exact hh ⟨hl,hr,hrep⟩

end OMA.R_oeis_a249903_R2_H3_R1
