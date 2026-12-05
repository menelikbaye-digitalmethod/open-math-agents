import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1
-- Credit: @natepol88-stack

/-!
Write e for the exponent of 257. For thirteen valuations v, a prime p divides
1 + 257^(2^v). When e/2^v is odd, p divides the same prime-power component of
the unitary divisor sum. Its successor would give a second supplier of 3 or 5,
either directly or through 23 or 11. The only valuation between 5 and 18
that survives is 10. The modular certificates below use repeated squaring.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem square_residue (p k : ℕ) :
    257^(2^k) % p = ((fun x : ℕ => (x*x)%p)^[k]) (257%p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      257^(2^(k+1)) % p = ((257^(2^k)%p)*(257^(2^k)%p))%p := by
        rw [pow_succ (2:ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

private theorem next_power {b e : ℕ} (div : b ∣ e) (excluded : e % (2*b) ≠ b) : 2*b ∣ e := by
  obtain ⟨k,rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ⟨j, by rw [hj]; ring⟩
  · exfalso
    apply excluded
    by_cases hb : b=0
    · simp [hb]
    have eq : b*k = 2*b*j+b := by rw [hj]; ring
    rw [eq, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (by omega : b < 2*b)]

set_option maxRecDepth 65536 in
private theorem exponent_gap {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P,(p+1) = 2^(a+1)*257^e*∏ p ∈ P,p)
    (h32 : e%32=0) (h5 : 5∈P) (h19 : 19∈P) :
    e % 2048 = 1024 ∨ 524288 ∣ e := by
  obtain ⟨child,_,unique,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=e) (by norm_num : Nat.Prime 257)) E
  have three (p : ℕ) (h3 : 3∣p+1) (hne : p≠5) : p∉P :=
    fun hp => hne (unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h3 (by decide))
  have five (p : ℕ) (hd : 5∣p+1) (hne : p≠19) : p∉P :=
    fun hp => hne (unique 5 (by decide) (by decide) (by decide) p hp 19 h19 hd (by decide))
  have chain (q p : ℕ) (hq : q.Prime) (hqk : q≠2 ∧ q≠257) (hd : q∣p+1)
      (absent : q∉P) : p∉P := fun hp =>
    absent (child q hq hqk.1 (by simpa using hqk.2) p hp hd)
  have reject (v p : ℕ) (hp : p.Prime) (hk : p≠2 ∧ p≠257)
      (res : ((1%p)+((fun x : ℕ => (x*x)%p)^[v]) (257%p))%p=0)
      (absent : p∉P) : e%(2*2^v) ≠ 2^v := by
    intro he
    have hd : p∣1+257^(2^v) := Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod, square_residue]; exact res)
    exact absent (seed p hp hk.1 (by simpa using hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z:=257) he)))
  have h5 : e % 64 ≠ 32 := reject 5 65537 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h6 : e % 128 ≠ 64 := reject 6 769 (by norm_num) (by decide) (by decide +kernel)
    (five _ (by decide) (by decide))
  have h7 : e % 256 ≠ 128 := reject 7 7681 (by norm_num) (by decide) (by decide +kernel)
    (chain 23 7681 (by norm_num) (by decide) (by decide) (three _ (by decide) (by decide)))
  have h8 : e % 512 ≠ 256 := reject 8 25601 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h9 : e % 1024 ≠ 512 := reject 9 40961 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h11 : e % 4096 ≠ 2048 := reject 11 114689 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h12 : e % 8192 ≠ 4096 := reject 12 319489 (by norm_num) (by decide) (by decide +kernel)
    (five _ (by decide) (by decide))
  have h13 : e % 16384 ≠ 8192 := reject 13 124665857 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h14 : e % 32768 ≠ 16384 := reject 14 163841 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h15 : e % 65536 ≠ 32768 := reject 15 11272193 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h16 : e % 131072 ≠ 65536 := reject 16 786433 (by norm_num) (by decide) (by decide +kernel)
    (chain 11 786433 (by norm_num) (by decide) (by decide) (three _ (by decide) (by decide)))
  have h17 : e % 262144 ≠ 131072 := reject 17 409993217 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  have h18 : e % 524288 ≠ 262144 := reject 18 26214401 (by norm_num) (by decide) (by decide +kernel)
    (three _ (by decide) (by decide))
  by_cases hx : e % 2048 = 1024
  · exact Or.inl hx
  right
  have d5 : 32 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr h32
  have d6 : 64 ∣ e := next_power d5 h5
  have d7 : 128 ∣ e := next_power d6 h6
  have d8 : 256 ∣ e := next_power d7 h7
  have d9 : 512 ∣ e := next_power d8 h8
  have d10 : 1024 ∣ e := next_power d9 h9
  have d11 : 2048 ∣ e := next_power d10 hx
  have d12 : 4096 ∣ e := next_power d11 h11
  have d13 : 8192 ∣ e := next_power d12 h12
  have d14 : 16384 ∣ e := next_power d13 h13
  have d15 : 32768 ∣ e := next_power d14 h14
  have d16 : 65536 ∣ e := next_power d15 h15
  have d17 : 131072 ∣ e := next_power d16 h16
  have d18 : 262144 ∣ e := next_power d17 h17
  have d19 : 524288 ∣ e := next_power d18 h18
  exact d19

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → n.factorization 257 % 2048 = 1024 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → 524288 ∣ n.factorization 257 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs h32 ha h5 h19
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) simple
  have mem {q : ℕ} (h : q.Prime) (h2 : q≠2) (hk : q≠257) (hd : q∣n) :
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨h2,Nat.mem_primeFactors.mpr ⟨h,hd,hn.2.ne'⟩⟩, by simpa using hk⟩
  rcases exponent_gap hP E h32 (mem (by norm_num) (by decide) (by decide) h5)
      (mem (by norm_num) (by decide) (by decide) h19) with he | he
  · exact (hA n hn hs h32 ha h5 h19 he).trans (le_max_left _ _)
  · exact (hB n hn hs h32 ha h5 h19 he).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R2
