import OMAStatements.S_oeis_a222219
import Mathlib.NumberTheory.Fermat

namespace OMA.R_oeis_a222219_R1

/-- Eventual exclusion for the interior offsets surviving the simultaneous sieve. -/
def H1 : Prop := ∃ B : ℕ, ∀ k d : ℕ, B ≤ k →
    ((d=3 ∧ k%24 ∈ ([0, 2, 5, 6, 8, 10, 12, 13, 14, 18, 21, 22] : List ℕ)) ∨
      (d=5 ∧ k%24 ∈ ([4, 8, 14, 16, 20, 22] : List ℕ)) ∨
      (d=7 ∧ k%24 ∈ ([3, 7, 15, 19] : List ℕ)) ∨
      (d=9 ∧ k%24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (d=11 ∧ k%24 ∈ ([6, 10, 18, 22] : List ℕ)) ∨
      (d=13 ∧ k%24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (d=15 ∧ k%24 ∈ ([4, 7, 16, 19] : List ℕ))) → ¬ ((2^k-d).Prime ∧ (2^k+(18-d)).Prime)

/-- The upper companion to a Mersenne prime in the two surviving progressions. -/
def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, B ≤ k → k.Prime → k%24 ∈ ([1,13] : List ℕ) →
    (2^k-1).Prime → ¬ (2^k+17).Prime

/-- The lower companion to a Fermat prime in the surviving progressions. -/
def H3 : Prop := ∃ B : ℕ, ∀ t : ℕ, B ≤ 2^t → (2^t)%24 ∈ ([8,16] : List ℕ) →
    (2^(2^t)+1).Prime → ¬ (2^(2^t)-17).Prime

lemma period (k : ℕ) : 2^k ≡ 2^(k%24) [MOD 16777215] := by
  have h : 2^24 ≡ 1 [MOD 16777215] := by decide
  calc
    2^k = 2^(k%24) * (2^24)^(k/24) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(k%24) * 1^(k/24) [MOD 16777215] := (h.pow _).mul_left _
    _ = _ := by simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma sieve {n k d : ℕ} (hn : 16777215 < n) (hp : n.Prime) (hq : (n+18).Prime)
    (he : n+d=2^k) (hd : d<18) :
    (d=1 ∧ k%24 ∈ ([1, 13] : List ℕ)) ∨ (d=17 ∧ k%24 ∈ ([0, 8, 16] : List ℕ)) ∨
      ((d=3 ∧ k%24 ∈ ([0, 2, 5, 6, 8, 10, 12, 13, 14, 18, 21, 22] : List ℕ)) ∨
      (d=5 ∧ k%24 ∈ ([4, 8, 14, 16, 20, 22] : List ℕ)) ∨
      (d=7 ∧ k%24 ∈ ([3, 7, 15, 19] : List ℕ)) ∨
      (d=9 ∧ k%24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (d=11 ∧ k%24 ∈ ([6, 10, 18, 22] : List ℕ)) ∨
      (d=13 ∧ k%24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (d=15 ∧ k%24 ∈ ([4, 7, 16, 19] : List ℕ))) := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have even : 2^k % 2 = 0 := by
    cases k with
    | zero => simp at he; omega
    | succ k => simp [pow_succ]
  let r := k%24
  let u := 2^r+16777215-d
  have congr : n ≡ u [MOD 16777215] := by
    apply Nat.ModEq.add_right_cancel' d
    rw [he, show u+d=2^r+16777215 from Nat.sub_add_cancel
      ((by omega : d ≤ 16777215).trans (Nat.le_add_left 16777215 (2^r)))]
    exact (period k).trans (by simp [Nat.ModEq,r])
  have cop {p : ℕ} (large : 16777215 < p) (pr : p.Prime) : p.Coprime 16777215 :=
    pr.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by decide) h).not_gt large)
  have tab : ∀ i : Fin 24, ∀ j : Fin 18, j.val % 2 = 1 →
      let a := 2^i.val+16777215-j.val
      a.Coprime 16777215 → (a+18).Coprime 16777215 →
      (j.val=1 ∧ i.val ∈ ([1, 13] : List ℕ)) ∨ (j.val=17 ∧ i.val ∈ ([0, 8, 16] : List ℕ)) ∨
      ((j.val=3 ∧ i.val ∈ ([0, 2, 5, 6, 8, 10, 12, 13, 14, 18, 21, 22] : List ℕ)) ∨
      (j.val=5 ∧ i.val ∈ ([4, 8, 14, 16, 20, 22] : List ℕ)) ∨
      (j.val=7 ∧ i.val ∈ ([3, 7, 15, 19] : List ℕ)) ∨
      (j.val=9 ∧ i.val ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (j.val=11 ∧ i.val ∈ ([6, 10, 18, 22] : List ℕ)) ∨
      (j.val=13 ∧ i.val ∈ ([5, 9, 17, 21] : List ℕ)) ∨
      (j.val=15 ∧ i.val ∈ ([4, 7, 16, 19] : List ℕ))) := by decide
  apply tab ⟨r,Nat.mod_lt _ (by decide)⟩ ⟨d,hd⟩ (by change d%2=1; omega)
  · exact congr.gcd_eq.symm.trans (cop hn hp)
  · exact (congr.add_right 18).gcd_eq.symm.trans (cop (by omega) hq)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a222219.main := by
  rintro ⟨A,interior⟩ ⟨B,mersenne⟩ ⟨C,fermat⟩
  let K := max A (max B C)
  apply (Set.finite_Iic (max 16777215 (2^K : ℕ))).subset
  intro n hn
  obtain ⟨hp,hq,k,lo,hi⟩ := hn
  change n ≤ max 16777215 (2^K)
  by_contra! large
  have hn' : 16777215 < n := lt_of_le_of_lt (le_max_left _ _) large
  have hk : K ≤ k := by
    by_contra! lt
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) lt.le
    have := lt_of_le_of_lt (le_max_right _ _) large
    omega
  have k2 : 1 < k := by
    by_contra! le
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) le
    norm_num at h
    omega
  let d := 2^k-n
  have he : n+d=2^k := by dsimp [d]; omega
  have hd : d<18 := by dsimp [d]; omega
  have pair : (2^k-d).Prime ∧ (2^k+(18-d)).Prime := by
    rwa [show 2^k-d=n by omega, show 2^k+(18-d)=n+18 by omega, and_iff_right hp]
  rcases sieve hn' hp hq he hd with ⟨edge,res⟩ | ⟨edge,res⟩ | rest
  · rw [edge] at pair
    exact mersenne k (by dsimp [K] at hk; omega)
      (Nat.prime_of_pow_sub_one_prime (by omega) pair.1).2 res pair.1 pair.2
  · rw [edge] at pair
    obtain ⟨t,eq⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : k ≠ 0) pair.2
    have nz : k%24 ≠ 0 := by
      intro z
      have div : 3 ∣ k := by omega
      rw [eq] at div
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow div)
    have small : k%24 ∈ ([8,16] : List ℕ) := by simpa [nz] using res
    have bound : C ≤ k := by dsimp [K] at hk; omega
    rw [eq] at pair small bound
    exact fermat t bound small pair.2 pair.1
  · exact interior k d ((le_max_left _ _).trans hk) rest pair

end OMA.R_oeis_a222219_R1
