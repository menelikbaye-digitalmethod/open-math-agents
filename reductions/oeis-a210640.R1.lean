import OMAStatements.S_oeis_a210640

namespace OMA.R_oeis_a210640_R1
open OMA.S_oeis_a210640

/-- The prime LCM up to the proposed cutoff has a factor missing from the
product of all pair differences of the tested values. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ n ∣ 6 →
  let D := ∏ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Ico 1 j, 2*(S j-S i)*(S j+S i)
  ¬ (((Finset.Ico 3 (n^2)).filter Nat.Prime).lcm id) ∣ D

/-- When all smaller odd primes are obstructed, split the effective composite
modulus between a difference and a sum of two partial sums. -/
def H2 : Prop := ∀ n m : ℕ, 0 < n → ¬ n ∣ 6 → 1 < m → m < n^2 →
  ¬ m.Prime → m%4 ≠ 2 →
  let t := if Even m then m/2 else m
  n ≤ t/2+1 →
  let D := ∏ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Ico 1 j, 2*(S j-S i)*(S j+S i)
  (∀ q : ℕ, q.Prime → 2 < q → q < m → q ∣ D) →
  ∃ i j u v : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ t=u*v ∧ u ∣ S j-S i ∧ v ∣ S j+S i

lemma monoS : Monotone S := by
  apply monotone_nat_of_le_succ
  intro k
  simp [S,Finset.sum_range_succ]

lemma difference {i j : ℕ} (h : i ≤ j) :
    2*S j^2-2*S i^2 = 2*(S j-S i)*(S j+S i) := by
  have le := monoS h
  zify [le,show 2*S i^2 ≤ 2*S j^2 by gcongr]
  ring

lemma separating {n q : ℕ} (hq : 1 < q)
    (miss : ¬ q ∣ ∏ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Ico 1 j, 2*(S j-S i)*(S j+S i)) :
    IsAdmissible n q := by
  refine ⟨hq,?_⟩
  intro i j hi hij hj eq
  have h := eq.dvd'
  rw [difference hij.le] at h
  apply miss
  have row : q ∣ ∏ r ∈ Finset.Ico 1 j, 2*(S j-S r)*(S j+S r) :=
    h.trans (Finset.dvd_prod_of_mem (fun r => 2*(S j-S r)*(S j+S r)) (Finset.mem_Ico.mpr ⟨hi,hij⟩))
  apply row.trans
  exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega,hj⟩)

lemma folded (x t : ℕ) (ht : 0 < t) :
    x^2 ≡ (min (x%t) (t-x%t))^2 [MOD t] := by
  have le := (Nat.mod_lt x ht).le
  rw [← ZMod.natCast_eq_natCast_iff]
  rcases le_total (x%t) (t-x%t) with h|h
  · simp [min_eq_left h,ZMod.natCast_mod]
  · simp [min_eq_right h,Nat.cast_sub le,ZMod.natCast_mod]

lemma capacity {n t : ℕ} (ht : 0 < t)
    (sep : ∀ i j, 1 ≤ i → i < j → j ≤ n → ¬ (S i^2 ≡ S j^2 [MOD t])) :
    n ≤ t/2+1 := by
  let f (i : ℕ) := min (S i%t) (t-S i%t)
  have size (i : ℕ) : f i < t/2+1 := by
    have := Nat.mod_lt (S i) ht
    dsimp [f]
    omega
  have neq {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) : f i ≠ f j := by
    intro e
    have a : S i^2 ≡ (f i)^2 [MOD t] := folded _ _ ht
    have b : S j^2 ≡ (f j)^2 [MOD t] := folded _ _ ht
    rw [e] at a
    exact sep i j hi hij hj (a.trans b.symm)
  have card := Finset.card_le_card_of_injOn (s:=Finset.Icc 1 n) (t:=Finset.range (t/2+1)) f
    (fun i _ => Finset.mem_range.mpr (size i)) (by
      intro i hi j hj e
      obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (neq hi h hj' e)
      · exact h
      · exact False.elim (neq hj h hi' e.symm))
  simpa using card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210640.main := by
  classical
  intro cover splitPair n m hn hex least
  let D := ∏ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Ico 1 j, 2*(S j-S i)*(S j+S i)
  let primes := (Finset.Ico 3 (n^2)).filter Nat.Prime
  have uncovered : ¬ primes.lcm id ∣ D := cover n hn hex
  obtain ⟨q,hq,miss⟩ : ∃ q ∈ primes, ¬ q ∣ D := by
    by_contra! all
    exact uncovered (Finset.lcm_dvd all)
  obtain ⟨⟨lo,hi⟩,_⟩ := (Finset.mem_filter.mp hq).imp_left Finset.mem_Ico.mp
  have mq := least.2 (separating (by omega : 1 < q) miss)
  have bound : m < n^2 := by omega
  have adm : IsAdmissible n m := least.1
  refine ⟨?_,bound⟩
  by_contra composite
  have m1 := adm.1
  have noHalf : m%4 ≠ 2 := by
    intro rem
    let v := m/2
    have e : m=2*v := by dsimp [v]; omega
    have v1 : 1 < v := by
      by_contra! small
      have m2 : m=2 := by omega
      exact composite (m2 ▸ Nat.prime_two)
    have odd : Odd v := by dsimp [v]; exact Nat.odd_iff.mpr (by omega)
    have av : IsAdmissible n v := by
      refine ⟨v1,?_⟩
      intro i j a b c h
      have lift := (Nat.ModEq.cancel_left_of_coprime odd.coprime_two_right.gcd_eq_one h).mul_left' 2
      exact adm.2 i j a b c (e ▸ lift)
    have := least.2 av
    omega
  let t := if Even m then m/2 else m
  have pos : 0 < t := by dsimp [t]; split <;> omega
  have lift {a b : ℕ} (h : a ≡ b [MOD t]) : 2*a ≡ 2*b [MOD m] := by
    by_cases even : Even m
    · have e : m = 2*(m/2) := by obtain ⟨r,er⟩ := even; omega
      have ht : t=m/2 := if_pos even
      rw [e]; exact ht ▸ h.mul_left' 2
    · have ht : t=m := if_neg even
      exact ht ▸ h.mul_left 2
  have cap := capacity pos (fun i j a b c h => adm.2 i j a b c (lift h))
  have earlier (q : ℕ) (_ : q.Prime) (lo : 2 < q) (lt : q < m) : q ∣ D := by
    by_contra missing
    exact lt.not_ge (least.2 (separating (by omega) missing))
  obtain ⟨i,j,u,v,a,b,c,eq,h₁,h₂⟩ := splitPair n m hn hex m1 bound composite noHalf cap earlier
  apply adm.2 i j a b c
  apply lift
  apply (Nat.modEq_iff_dvd' (by have := monoS b.le; gcongr)).mpr
  have e : S j^2-S i^2=(S j-S i)*(S j+S i) := by
    have le := monoS b.le
    zify [le,show S i^2 ≤ S j^2 by gcongr]
    ring
  change t = u*v at eq
  rw [e,eq]
  exact Nat.mul_dvd_mul h₁ h₂

end OMA.R_oeis_a210640_R1
