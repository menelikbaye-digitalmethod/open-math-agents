import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R1
/- References:
Denyven, joint residue potential, desk collaboration note 389829, 2026.
ayutaz, modulo 31 obstruction, desk collaboration note 224379, 2026.
zarnab222-dev, stationary phases, PR 46821, 2026.
https://github.com/lefttosolve2/open-math-agents/pull/46821
The valuation lemma is copied from the sibling proof
Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R1.H1.lean.
-/

namespace OMA.Erdos1052Chain

open Finset

private theorem valuation_ge_five {p : ℕ} (hp : 32 ∣ 1 + p) :
    5 ≤ (1 + p).factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + p ≠ 0)).mp hp

private theorem residue_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q < p) :
    p % q ≠ 0 :=
  fun hz => (Nat.ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Nat.dvd_iff_mod_eq_zero.mpr hz))

private theorem pow_residue (q b k : ℕ) (hb : 2 ^ b % q = 1) :
    2 ^ k % q = 2 ^ (k % b) % q := by
  have hs : k = k % b + b * (k / b) := (Nat.mod_add_div k b).symm
  conv_lhs => rw [hs, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ b), hb, one_pow]
  simp

private theorem jump_residue {q b k x y : ℕ} (hb : 2 ^ b % q = 1)
    (hj : 2 ^ k * y = 1 + x) :
    (1 + x % q) % q = ((2 ^ (k % b) % q) * (y % q)) % q := by
  calc
    (1 + x % q) % q = (1 + x) % q := by
      rw [Nat.add_mod 1 x q, Nat.add_mod 1 (x % q) q, Nat.mod_mod]
    _ = _ := by rw [← hj, Nat.mul_mod, pow_residue q b k hb]

private theorem odd_valuation {k x y : ℕ} (h : 2 ^ k * y = 1 + x)
    (hx : x % 3 = 1) (hy : y % 3 = 1) : Odd k := by
  have hr := jump_residue (q := 3) (b := 2) (by decide) h
  rw [hx, hy] at hr
  have hb : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hn : k % 2 ≠ 0 := by
    intro h0
    rw [h0] at hr
    norm_num at hr
  exact ⟨k / 2, by omega⟩

private theorem residue_three {k x y : ℕ} (h : 2 ^ k * y = 1 + x)
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) : x % 3 = 1 := by
  have hr := jump_residue (q := 3) (b := 2) (by decide) h
  have hb : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hl : y % 3 < 3 := Nat.mod_lt _ (by decide)
  have hr' : x % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h0 | h1
  · rw [h0] at hr
    norm_num at hr
    omega
  · rw [h1] at hr
    norm_num at hr
    omega

private theorem next_mass {k x y : ℕ} (hk : 5 ≤ k) (hj : 2 ^ k * y = 1 + x) :
    32 * y ≤ 1 + x := by
  rw [← hj]
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)

private theorem edge31 {k x y : ℕ} (hk : 5 ≤ k) (ho : Odd k)
    (hj : 2 ^ k * y = 1 + x) (hy : y % 31 ≠ 0) :
    (x % 31 < y % 31 ∨ (7 ≤ k ∧ ¬ 5 ∣ k)) ∧
      107 + 2 * (x % 31) ≤ 21 * k + 2 * (y % 31) := by
  have hr := jump_residue (q := 31) (b := 5) (by decide) hj
  have hxlt : x % 31 < 31 := Nat.mod_lt _ (by decide)
  have hylt : y % 31 < 31 := Nat.mod_lt _ (by decide)
  have hkm : 5 ∣ k → x % 31 < y % 31 := by
    intro hd
    rw [Nat.dvd_iff_mod_eq_zero.mp hd] at hr
    norm_num at hr
    omega
  obtain ⟨j, hj'⟩ := ho
  constructor
  · by_cases hd : 5 ∣ k
    · exact Or.inl (hkm hd)
    · exact Or.inr ⟨by omega, hd⟩
  · by_cases h5 : k = 5
    · have := hkm (by omega)
      omega
    by_cases h7 : k = 7
    · rw [h7] at hr
      change (1+x%31)%31 = (4*(y%31))%31 at hr
      clear hkm hj
      generalize x % 31 = X at *
      generalize y % 31 = Y at *
      interval_cases Y <;> omega
    omega

private theorem phase_edge {k x y : ℕ}
    (ho : Odd k) (hj : 2 ^ k * y = 1 + x)
    (hx0 : x % 5 ≠ 0) (hy0 : y % 5 ≠ 0)
    (hx4 : x % 5 ≠ 4) (hy4 : y % 5 ≠ 4) :
    (x % 5 = 1 ∧ y % 5 = 1 ∧ k % 4 = 1) ∨
    (x % 5 = 2 ∧ y % 5 = 1 ∧ k % 4 = 3) ∨
    (x % 5 = 3 ∧ y % 5 = 2 ∧ k % 4 = 1) ∨
    (x % 5 = 3 ∧ y % 5 = 3 ∧ k % 4 = 3) := by
  have hr := jump_residue (q := 5) (b := 4) (by decide) hj
  have hxlt : x % 5 < 5 := Nat.mod_lt _ (by decide)
  have hylt : y % 5 < 5 := Nat.mod_lt _ (by decide)
  have hklt : k % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨j, hj'⟩ := ho
  rcases (show k % 4 = 1 ∨ k % 4 = 3 by omega) with h1 | h3
  · rw [h1] at hr
    change (1+x%5)%5 = (2*(y%5))%5 at hr
    clear hj
    generalize x % 5 = X at *
    generalize y % 5 = Y at *
    interval_cases Y <;> omega
  · rw [h3] at hr
    change (1+x%5)%5 = (3*(y%5))%5 at hr
    clear hj
    generalize x % 5 = X at *
    generalize y % 5 = Y at *
    interval_cases Y <;> omega

private theorem window {f v : ℕ → ℕ} {K m : ℕ} (hm : 2 * m + 2 ≤ K)
    (he : ∀ i < K,
      (f i % 5 = 1 ∧ f (i+1) % 5 = 1 ∧ v i % 4 = 1) ∨
      (f i % 5 = 2 ∧ f (i+1) % 5 = 1 ∧ v i % 4 = 3) ∨
      (f i % 5 = 3 ∧ f (i+1) % 5 = 2 ∧ v i % 4 = 1) ∨
      (f i % 5 = 3 ∧ f (i+1) % 5 = 3 ∧ v i % 4 = 3)) :
    ∃ s : ℕ, s + m ≤ K ∧ ∃ h : ℕ, (h = 1 ∨ h = 3) ∧
      (∀ i ≤ m, f (s+i) % 5 = h) ∧ ∀ i < m, v (s+i) % 4 = h := by
  by_cases hmid : f (m+1) % 5 = 1
  · have hf (i : ℕ) (hi : m+1 ≤ i) (hiK : i ≤ K) : f i % 5 = 1 := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases heq : i+1 = m+1
        · simpa only [heq] using hmid
        · have hprev := ih (by omega) (by omega)
          have := he i (by omega)
          omega
    refine ⟨m+1, by omega, 1, Or.inl rfl, fun i hi => hf _ (by omega) (by omega), ?_⟩
    intro i hi
    have hsource := hf (m+1+i) (by omega) (by omega)
    have := he (m+1+i) (by omega)
    omega
  · have hb (j : ℕ) (hj : j ≤ m) : f (m-j) % 5 = 3 := by
      induction j with
      | zero =>
        have := he m (by omega)
        simp only [Nat.sub_zero]
        omega
      | succ j ih =>
        have hnext : m - (j+1) + 1 = m-j := by omega
        have := he (m-(j+1)) (by omega)
        rw [hnext] at this
        have := ih (by omega)
        omega
    have hf (i : ℕ) (hi : i ≤ m) : f i % 5 = 3 := by
      have heq : m - (m-i) = i := by omega
      simpa only [heq] using hb (m-i) (by omega)
    refine ⟨0, by omega, 3, Or.inr rfl, ?_, ?_⟩
    · simpa only [zero_add] using hf
    · intro i hi
      have hnext := hf (i+1) (by omega)
      have := he i (by omega)
      simp only [zero_add]
      omega

private theorem telescope {v g : ℕ → ℕ} {a b n : ℕ}
    (h : ∀ i < n, a + g i ≤ b * v i + g (i+1)) :
    a*n + g 0 ≤ b * (∑ i ∈ range n, v i) + g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n (by omega)
    have hp := ih (fun i hi => h i (by omega))
    rw [sum_range_succ, Nat.mul_succ, Nat.mul_add]
    omega

end OMA.Erdos1052Chain

namespace OMA.Erdos1052Chain

-- Entries fit in five bits and are indexed by residues modulo 5 * 13 * 31.
private def packedPotential : ℕ := 0x771cdf7bacd3bd777bded290ef6d17f7bdacfbdee37dec39def7278f7b7e63bdef67decb9cef7bde77bad63bdbd29decfbdef67ca77ad6d3bdef7bdeef99ef59cef7b973bbd85f1def7b3ef6bcef7b8debbddf2ddeef32ef73def7b5b57bdaea7def67aef6fab77b7e77bd9d57dedb38ef7bd9f7bddf3bddf2fdee316ef6fcbf7a4ef7bdd5e9def7bcef7b8bf7badd3bd9f3bdeb788ef5b5af7bdef7bd8f39dee335ef75cd77b2c5bbd5f7bdec69def655cf7bde4fbdbe29deeb9def4e42f7b3d63bdef75debb3cef67caf7b6c6fbdde2fdecbbdef7b4df7b3947bdee27dee398ef65cef7b758bbdef79def7b7ef77ce77b8be7bddf35dee6b6ef73def7b5e63bd8569def671ef6d6cf7aee77bdb4bbdec359ef7bda77b6cefbddf35dedb96ef5baa77baef7bdcdebdec391ef7b8b77b7de3bdcf3bdef73bef775af7bdec3bdb739dedef9ef77cd77bdef3bd477bdeee55ef6527f7bde57bdcda9deb7bdef5dcc77add57bdef61decf9bef6fcaf7bae77bdde73debfbdef6b78f7b0b3fbdededdeef78ef75cef7a8457bdd727def7aeef6dccf7b4de7bdeeb7deef37ef6ddef7b4e57bd7be7def6f5ef7bde77bae77bddbe5deab38ef7bd9f7b3e73bdcf7bdedf9bef776a77b4ef7bda5ebdebb74ef7b4ef7b7de7bd873bdee2cfef719bf7bdebbbd86f9def39aef71abf7afe4bbd2f7bdee6f5ef58c9f7bdcefbdcef3dee39def6bc677bbb63bdef67def7bcef719d77bbe6fbdc625deb3bdef654af7b5ef7bdef31dedf15ef5fcef7af2a7bdaeefdef7bdef65be77b8e5bbdc637dedb36ef67def7b9c4bbd9cf5def716ef77ccf7abe77bd4b0ddeb2f5ef7bddf7afe67bdae75deeb9bef776bf7baef7bdef79ded275ef7b89f7b7c67bdb73bded263ef65def7bdee3bd9e79deef7aef6dcdf7b6ddbbd177bdede59ef61ca77bdac7bdc6b3dee39def73a077a9d6bbdef61dec79cef6f7d77bae63bd8d25def7bdef6d2b77b3a53bdef23deeed9ef71cef7bdef3bd7df1def7b3ef6dce77b8e6bbdde37deefbdef61def7b6bcbbda461def6f5ef69bb77b1e77bd8273dedf95ef7bd877bae73bdaf2fdee39bef714d77b7ef7bdaf25dec634ef7b8b77b7de7bdef3bdeaa16ef5999f7bdebbbdb675deeb9aef7bde77bccdfbdc77bdedaf0ef6bca77bdad7bdaf7bdee39def7379f7bad4fbdef5dded39cef677ef7bbe63bdc72fde9bbdef692af7ae753bded63dee6daef69cef7b9e43bd8defdef7b2ef63ce77bde6fbdd731decf33ef5bdef7b4bd3bdbda9def7bcef77bb77b9e77bdb19bdedf98ef7bd9f7b6ef7bd9f2fdeeb36ef719bf7b4ef7bdc6ebdead7def7b8cf7b5e5bbd9f3bdec5aaef5d5bf7bdecbbd9f39dee377ef73cdf7b6b5fbdc77bded6d4ef7b7df7bd9dbbdbea9debf9def5743f7b4d4fbdef79dec75bef77baf7b7d6bbd772fde8fbdef73def7b1e63bdee2ddee759ef75cef7a5d93bd5d7bdef7b9ef63ce77b8c6bbddf37deead7ef55def7b49ebbd946bdef792ef717c77aee77bda0c3def75bef7bda77b6df3bdc733dee39aef6b8a77bdef7bdd62fdee231ef7b8b77bbe67bdd73bdedbbdef51cc77bdecfbddf37ded73aef77ac77bba77bdc77bdedb95ef6738f7bdc5bbdbe31ded79def651d77aed63bdef67dedb9cef77ccf7bae6fbdee77deefbdef6f7977afe3fbded6ddedb76ef7bdef7b9c5fbddea9def7afef63bdf7b5e5fbdc77bdec398ef4fdef7b9bc3bd8429def736ef77bef7bae77bd3729deaef8ef7bd9f7b5e67bdbe75d

private def potential (x : ℕ) : ℕ :=
  min 29 ((packedPotential >>> (5 * (x % 2015))) % 32)

private def potentialCheck (k y : ℕ) : Prop :=
  let x := ((2 ^ k % 2015) * y + 2014) % 2015
  x % 5 ≠ 0 → x % 13 ≠ 0 → x % 31 ≠ 0 →
  y % 5 ≠ 0 → y % 13 ≠ 0 → y % 31 ≠ 0 →
  11 + potential x ≤ 2*k + potential y

private instance (k y : ℕ) : Decidable (potentialCheck k y) := by
  unfold potentialCheck
  infer_instance

private theorem potentialBlock0 (b : ℕ) (hl : 0 ≤ b) (hu : b < 8) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock1 (b : ℕ) (hl : 8 ≤ b) (hu : b < 16) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock2 (b : ℕ) (hl : 16 ≤ b) (hu : b < 24) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock3 (b : ℕ) (hl : 24 ≤ b) (hu : b < 32) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock4 (b : ℕ) (hl : 32 ≤ b) (hu : b < 40) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock5 (b : ℕ) (hl : 40 ≤ b) (hu : b < 48) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock6 (b : ℕ) (hl : 48 ≤ b) (hu : b < 56) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialBlock7 (b : ℕ) (hl : 56 ≤ b) (hu : b < 64) :
    ∀ j : Fin 32, ∀ t : Fin 8, potentialCheck (5 + 2*t.val) (32*b+j.val) := by
  interval_cases b <;> decide

private theorem potentialCertificate (u : ℕ) (hu : u < 2015) (t : Fin 8) :
    potentialCheck (5 + 2*t.val) u := by
  let b := u / 32
  let j : Fin 32 := ⟨u % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32*b + j.val = u := by dsimp [b, j]; omega
  rw [← he]
  have hb : b < 64 := by dsimp [b]; omega
  by_cases hb0 : b < 8
  · exact potentialBlock0 b (by omega) hb0 j t
  by_cases hb1 : b < 16
  · exact potentialBlock1 b (by omega) hb1 j t
  by_cases hb2 : b < 24
  · exact potentialBlock2 b (by omega) hb2 j t
  by_cases hb3 : b < 32
  · exact potentialBlock3 b (by omega) hb3 j t
  by_cases hb4 : b < 40
  · exact potentialBlock4 b (by omega) hb4 j t
  by_cases hb5 : b < 48
  · exact potentialBlock5 b (by omega) hb5 j t
  by_cases hb6 : b < 56
  · exact potentialBlock6 b (by omega) hb6 j t
  exact potentialBlock7 b (by omega) hb j t

private theorem potential_edge {k x y : ℕ} (hk : 5 ≤ k) (ho : Odd k)
    (hj : 2 ^ k * y = 1 + x)
    (hx5 : x % 5 ≠ 0) (hx13 : x % 13 ≠ 0) (hx31 : x % 31 ≠ 0)
    (hy5 : y % 5 ≠ 0) (hy13 : y % 13 ≠ 0) (hy31 : y % 31 ≠ 0) :
    11 + potential x ≤ 2*k + potential y := by
  by_cases hlarge : 20 ≤ k
  · have hx : potential x ≤ 29 := min_le_left _ _
    omega
  obtain ⟨s, hs⟩ := ho
  let t : Fin 8 := ⟨s-2, by omega⟩
  have hk' : 5 + 2*t.val = k := by dsimp [t]; omega
  have hcert := potentialCertificate (y % 2015) (Nat.mod_lt _ (by decide)) t
  rw [hk'] at hcert
  have hr : (2 ^ k % 2015) * (y % 2015) ≡ 1+x [MOD 2015] := by
    unfold Nat.ModEq
    rw [← Nat.mul_mod, hj]
  have hx : ((2 ^ k % 2015) * (y % 2015) + 2014) % 2015 = x % 2015 := by
    calc
      _ = (1 + x + 2014) % 2015 := hr.add (Nat.ModEq.refl 2014)
      _ = _ := by rw [show 1 + x + 2014 = x + 2015 by omega]; simp
  unfold potentialCheck at hcert
  rw [hx] at hcert
  have h5 (n : ℕ) : n % 2015 % 5 = n % 5 := Nat.mod_mod_of_dvd _ (by decide)
  have h13 (n : ℕ) : n % 2015 % 13 = n % 13 := Nat.mod_mod_of_dvd _ (by decide)
  have h31 (n : ℕ) : n % 2015 % 31 = n % 31 := Nat.mod_mod_of_dvd _ (by decide)
  simp only [h5, h13, h31] at hcert
  simpa only [potential, Nat.mod_mod] using hcert hx5 hx13 hx31 hy5 hy13 hy31

end OMA.Erdos1052Chain
namespace OMA.Erdos1052Chain

open Finset

private theorem source_ne_four {k x y : ℕ} (he : 2 ^ k * y = 1 + x)
    (hy : y % 5 ≠ 0) : x % 5 ≠ 4 := by
  intro hx
  have hd : 5 ∣ 1 + x := by omega
  rw [← he] at hd
  rcases (Nat.prime_five.dvd_mul.mp hd) with hp | hp
  · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hp)
  · exact hy (Nat.dvd_iff_mod_eq_zero.mp hp)

private theorem sum_tail {v : ℕ → ℕ} {K L : ℕ} (hKL : K ≤ L)
    (hv : ∀ i < L, 5 ≤ v i) :
    (∑ i ∈ range K, v i) + 5 * (L-K) ≤ ∑ i ∈ range L, v i := by
  induction L with
  | zero =>
    have he : K = 0 := by omega
    simp [he]
  | succ L ih =>
    by_cases he : K = L+1
    · subst K
      simp
    · have hprev := ih (by omega) (fun i hi => hv i (by omega))
      have hlast := hv L (by omega)
      rw [sum_range_succ]
      omega

end OMA.Erdos1052Chain

open OMA.Erdos1052Chain

-- Step H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R1 (reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R1.H1 := by
  classical
  intro S L f hp hm hj
  dsimp only
  let v i := (1 + f i).factorization 2
  let r i := f i % 31
  let K := L-2
  let D i := Odd (v i) ∧ 7 ≤ v i ∧ ¬ 5 ∣ v i ∧ r (i+1) ≤ r i
  let B i : ℕ := if D i then 1 else 0
  let W n := ∑ i ∈ Finset.range n, v i
  let E n := ∑ i ∈ Finset.range n, B i
  have eCard : E L = ((Finset.range L).filter D).card := by
    simpa only [E, B, Nat.cast_id] using (Finset.sum_boole (R := ℕ) D (Finset.range L))
  have hK : K ≤ L := by omega
  have hgap : L-K ≤ 2 := by omega
  have primeF (i : ℕ) (hi : i ≤ L) : (f i).Prime := hp _ (hm i hi)
  have minV (i : ℕ) (hi : i < L) : 5 ≤ v i := valuation_ge_five (hj i hi).1
  have eqJump (i : ℕ) (hi : i < L) : 2 ^ v i * f (i+1) = 1 + f i := by
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
    simpa only [(hj i hi).2] using eqn
  have jumpBound (i : ℕ) (hi : i < L) : 32 * f (i+1) ≤ 1 + f i :=
    next_mass (minV i hi) (eqJump i hi)
  have big (i : ℕ) (hi : i < L) : 31 < f i := by
    have hnext := (primeF (i+1) (by omega)).two_le
    have := jumpBound i hi
    omega
  have decrease (i : ℕ) (hi : i < L) : f (i+1) < f i := by
    have hnext := (primeF (i+1) (by omega)).two_le
    have := jumpBound i hi
    omega
  have anti (j : ℕ) (hjL : j ≤ L) (i : ℕ) (hij : i < j) : f j < f i := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hd := decrease j (by omega)
      by_cases he : i = j
      · simpa only [he] using hd
      · exact hd.trans (ih (by omega) (by omega))
  have ledger : W L ≤ ∑ p ∈ S, (1+p).factorization 2 := by
    have hinj : Set.InjOn f ↑(Finset.range L) := by
      intro i hi j hjs he
      have hiL := Finset.mem_range.mp hi
      have hjL := Finset.mem_range.mp hjs
      rcases lt_trichotomy i j with hh | hh | hh
      · exact ((anti j (by omega) i hh).ne he.symm).elim
      · exact hh
      · exact ((anti i (by omega) j hh).ne he).elim
    have hsub : (Finset.range L).image f ⊆ S := by
      intro p hmem
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact hm i (Nat.le_of_lt (Finset.mem_range.mp hi))
    calc
      W L = ∑ p ∈ (Finset.range L).image f, (1+p).factorization 2 := (Finset.sum_image (f := fun p : ℕ => (1+p).factorization 2) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have res (q i : ℕ) (hq : q.Prime) (hq' : q ≤ 31) (hi : i < L) : f i % q ≠ 0 :=
    residue_ne_zero (primeF i (Nat.le_of_lt hi)) hq (lt_of_le_of_lt hq' (big i hi))
  have oddV (i : ℕ) (hi : i < K) : Odd (v i) := by
    have hres (j : ℕ) (h : j < L) : f j % 3 ≠ 0 :=
      res 3 j Nat.prime_three (by decide) h
    exact odd_valuation (eqJump i (by omega))
      (residue_three (eqJump i (by omega)) (hres i (by omega)) (hres (i+1) (by omega)))
      (residue_three (eqJump (i+1) (by omega)) (hres (i+1) (by omega)) (hres (i+2) (by omega)))
  have step31 (i : ℕ) (hi : i < K) :
      (r i < r (i+1) ∨ (7 ≤ v i ∧ ¬ 5 ∣ v i)) ∧
      107 + 2 * r i ≤ 21 * v i + 2 * r (i+1) :=
    edge31 (minV i (by omega)) (oddV i hi) (eqJump i (by omega))
      (res 31 (i+1) (by decide) le_rfl (by omega))
  have perCount (i : ℕ) (hi : i < K) : 1 + r i ≤ 30 * B i + r (i+1) := by
    have hs := (step31 i hi).1
    have hr : r i < 31 := Nat.mod_lt _ (by decide)
    have hr' : r (i+1) ≠ 0 := res 31 (i+1) (by decide) le_rfl (by omega)
    by_cases hd : D i
    · simp only [B, if_pos hd]
      omega
    · simp only [B, if_neg hd, Nat.mul_zero, zero_add]
      change ¬ (Odd (v i) ∧ 7 ≤ v i ∧ ¬ 5 ∣ v i ∧ r (i+1) ≤ r i) at hd
      rcases hs with hlt | ⟨hv, hnd⟩
      · omega
      · have hlt := Nat.lt_of_not_ge (fun hle => hd ⟨oddV i hi, hv, hnd, hle⟩)
        omega
  have density : (L-3)/30 ≤ E L := by
    have hs : 1*K + r 0 ≤ 30 * E K + r K := telescope perCount
    have hEK : E K ≤ E L := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hK) (fun _ _ _ => Nat.zero_le _)
    have hr : r K < 31 := Nat.mod_lt _ (by decide)
    omega
  have cost : 5*L+2*E L ≤ W L := by
    calc
      5*L+2*E L = ∑ i ∈ Finset.range L, (5+2*B i) := by
        simp [E, Finset.sum_add_distrib, Finset.mul_sum]
        omega
      _ ≤ W L := by
        apply Finset.sum_le_sum
        intro i hi
        have hv := minV i (Finset.mem_range.mp hi)
        by_cases hd : D i
        · have h7 : 7 ≤ v i := hd.2.1
          simpa [B, hd] using h7
        · simpa [B, hd] using hv
  have prefixBound (m : ℕ) (h : m ≤ K) :
      107*m+2*r 0 ≤ 21*W m+2*r m :=
    telescope (fun i hi => (step31 i (by omega)).2)
  have last : W K + 5*(L-K) ≤ W L := sum_tail hK minV
  have total : 107*L ≤ 21*W L+64 := by
    have hs := prefixBound K le_rfl
    have hr : r K < 31 := Nat.mod_lt _ (by decide)
    omega
  have phase (m : ℕ) (hm' : 2*m+3 < L) :
      ∃ s : ℕ, s+m ≤ L ∧ ∃ h : ℕ, (h=1 ∨ h=3) ∧
        (∀ i ≤ m, f (s+i)%5=h) ∧ ∀ i < m, v (s+i)%4=h := by
    have hres (j : ℕ) (h : j < L) : f j % 5 ≠ 0 :=
      res 5 j Nat.prime_five (by decide) h
    obtain ⟨s, hsm, h, he, hf, hv⟩ := window (f := f) (v := v) (K := K) (m := m) (by omega)
      (fun i hi => phase_edge (oddV i hi) (eqJump i (by omega)) (hres i (by omega))
        (hres (i+1) (by omega)) (source_ne_four (eqJump i (by omega)) (hres (i+1) (by omega)))
        (source_ne_four (eqJump (i+1) (by omega)) (hres (i+2) (by omega))))
    exact ⟨s, hsm.trans hK, h, he, hf, hv⟩
  have joint : 11*L ≤ 2*W L+32 := by
    have hlocal (i : ℕ) (hi : i < K) :
        11 + potential (f i) ≤ 2 * v i + potential (f (i+1)) := by
      exact potential_edge (minV i (by omega)) (oddV i hi) (eqJump i (by omega))
        (res 5 i Nat.prime_five (by decide) (by omega)) (res 13 i (by decide) (by decide) (by omega))
        (res 31 i (by decide) le_rfl (by omega))
        (res 5 (i+1) Nat.prime_five (by decide) (by omega))
        (res 13 (i+1) (by decide) (by decide) (by omega))
        (res 31 (i+1) (by decide) le_rfl (by omega))
    have hs : 11*K + potential (f 0) ≤ 2*W K + potential (f K) := telescope hlocal
    have hpot : potential (f K) ≤ 29 := min_le_left _ _
    omega
  change (L-3)/30 ≤ ((Finset.range L).filter D).card ∧ _
  rw [← eCard]
  exact ⟨density, cost.trans ledger, total.trans (by omega),
    fun m h => prefixBound m (by omega), phase, joint, joint.trans (by omega)⟩
