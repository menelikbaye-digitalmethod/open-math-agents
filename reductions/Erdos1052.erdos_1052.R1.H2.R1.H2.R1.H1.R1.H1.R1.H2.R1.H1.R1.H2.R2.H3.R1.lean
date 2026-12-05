import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1
theorem shared_window_donor {a b z : ℕ} (hab : a < b)
    (ha : (a+1 = 2*z ∧ z%3=1) ∨ (a+1 = 4*z ∧ z%3=2) ∨ (a+3=4*z ∧ z%3=1))
    (hb : (b+1 = 2*z ∧ z%3=1) ∨ (b+1 = 4*z ∧ z%3=2) ∨ (b+3=4*z ∧ z%3=1))
    (hz : 25000 ≤ z) (hi : b < 126943) (lo : 100000 ≤ b) :
    a + 1 = 2*z ∧ b = 2*a-1 ∧ 25001 ≤ z ∧ z ≤ 31736 ∧ z%3 = 1 := by
  omega
theorem donor_capacity {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (cap : (1+5/(x:ℚ))*(1+5/(y:ℚ)) ≤ 5001/5000) :
    25000*(x+y)+125000 ≤ x*y := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  field_simp at cap
  exact_mod_cast (show (25000:ℚ)*((x:ℚ)+y)+125000 ≤ x*y by linarith only [cap])

theorem donor_floor {x y : ℕ} (hy : y ≤ 63472)
    (cap : 25000*(x+y)+125000 ≤ x*y) : 41249 ≤ x := by
  by_contra! h
  nlinarith [Nat.sub_add_cancel (show x ≤ 41248 by omega),
    Nat.mul_le_mul (show x ≤ 41248 by omega) (show y ≤ 63472 by omega)]
private theorem budget {S T : Finset ℕ} (hthin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hT : T ⊆ S) : ∏ z ∈ T, (1+5/(z:ℚ)) ≤ 5001/5000 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hT (fun z _ => by positivity) ?_) hthin
  intro z _ _
  have : (0:ℚ) ≤ 5 / (z:ℚ) := by positivity
  linarith

def H1 : Prop :=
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    (∃ z ∈ S, 25001 ≤ z ∧ z ≤ 31736 ∧ z%3=1 ∧ window (2*z-1) ∧ window (4*z-3) ∧
      ∀ q, window q → q=2*z-1 ∨ q=4*z-3) →
    padicValNat 2 n ≤ A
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    (∃ x ∈ S, ∃ y ∈ S, 41249 ≤ x ∧ x < y ∧ y ≤ 63472 ∧ x%3=1 ∧ y%3=1 ∧
      25000*(x+y)+125000 ≤ x*y ∧ window (2*x-1) ∧ window (2*y-1) ∧ 100000 ≤ 2*y-1 ∧
      ∀ q, window q → q=2*x-1 ∨ q=2*y-1) →
    padicValNat 2 n ≤ A
set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H3 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small extra window classified pair
  obtain ⟨a,b,⟨wa,la,x,hx,ux,sx⟩,⟨wb,lb,y,hy,uy,sy⟩,hab,hb,last⟩ := pair
  have hi : b < 126943 := wb.2
  have hx0 := floor x hx
  have hy0 := floor y hy
  by_cases eq : x=y
  · subst y
    obtain ⟨ax,ba,lx,ux',xm⟩ := shared_window_donor (z := x) hab (sx.imp_right (fun h => h.imp_right (fun t => ⟨t.1,t.2.1⟩))) (sy.imp_right (fun h => h.imp_right (fun t => ⟨t.1,t.2.1⟩))) hx0 hi hb
    have ea : a = 2*x-1 := by clear * - ax; omega
    have eb : b = 4*x-3 := by clear * - ax ba; omega
    refine le_trans ?_ (le_max_left A B)
    apply hA n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small
    exact ⟨x,hx,lx,ux',xm,ea ▸ wa,eb ▸ wb,fun q hq => by simpa [← ea,← eb] using last q hq⟩
  · have ht := budget thin (T := {x,y}) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    rw [Finset.prod_pair eq] at ht
    have cap := donor_capacity (by clear * - hx0; omega : 0<x) (by clear * - hy0; omega : 0<y) ht
    have lx := donor_floor uy cap
    have ly := donor_floor ux (by simpa [Nat.add_comm,Nat.mul_comm] using cap)
    have ha : a < 126943 := wa.2
    have ea : a = 2*x-1 := by clear * - sx ha lx; rcases sx with s|s|s <;> omega
    have eb : b = 2*y-1 := by clear * - sy hi ly; rcases sy with s|s|s <;> omega
    have xm : x%3=1 := by clear * - sx ha lx; rcases sx with s|s|s <;> omega
    have ym : y%3=1 := by clear * - sy hi ly; rcases sy with s|s|s <;> omega
    refine le_trans ?_ (le_max_right A B)
    apply hB n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small
    exact ⟨x,hx,y,hy,lx,by clear * - ea eb hab; omega,uy,xm,ym,cap,ea ▸ wa,eb ▸ wb,by clear * - eb hb; omega,fun q hq => by simpa [← ea,← eb] using last q hq⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1
