import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1
-- Credit: @Carson1903
-- Eliminates 20 new prime classes k directly in main via prime-cascade collisions/squares,
-- and splits 14 further solvable classes into H1..H3 plus the narrowed core H4.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

private lemma foldl_pow_mod (p b : ℕ) (bits : List ℕ) (acc e : ℕ)
    (hacc : acc = b ^ e % p) :
    bits.foldl (fun x v => (x * x * b ^ v) % p) acc =
      b ^ (bits.foldl (fun n v => 2 * n + v) e) % p := by
  induction bits generalizing acc e with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [hacc]
    calc (b ^ e % p * (b ^ e % p) * b ^ v) % p
        = ((b ^ e % p * (b ^ e % p)) % p * b ^ v) % p := by rw [Nat.mod_mul_mod]
      _ = ((b ^ e * b ^ e) % p * b ^ v) % p := by rw [← Nat.mul_mod]
      _ = (b ^ e * b ^ e * b ^ v) % p := Nat.mod_mul_mod _ _ _
      _ = b ^ (2 * e + v) % p := by rw [← pow_add, ← two_mul, ← pow_add]

private lemma pow_mod_of_bits {p b e r : ℕ} (bits : List ℕ)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e)
    (hr : bits.foldl (fun x v => (x * x * b ^ v) % p) (1 % p) = r) :
    b ^ e % p = r := by
  have h := foldl_pow_mod p b bits (1 % p) 0 (by simp)
  rw [he, hr] at h
  exact h.symm

private lemma dvd_two_pow_add_one {a e0 p : ℕ} (bits : List ℕ)
    (hmod : a % (2 * e0) = e0)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e0)
    (hr : (bits.foldl (fun x v => (x * x * 2 ^ v) % p) (1 % p) + 1) % p = 0) :
    p ∣ 2 ^ a + 1 := by
  have h1 : 1 + 2 ^ e0 ∣ 1 + 2 ^ a :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul hmod
  have h2 : p ∣ 1 + 2 ^ e0 := by
    rw [add_comm, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have hp := pow_mod_of_bits (p := p) (b := 2) (e := e0) bits he rfl
    rw [hp, Nat.add_mod_mod]
    exact hr
  simpa [add_comm] using h2.trans h1

private lemma zmod_pow_eq_of_bits {p a e r : ℕ} (bits : List ℕ)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e)
    (hr : bits.foldl (fun x v => (x * x * a ^ v) % p) (1 % p) = r) :
    ((a : ZMod p) ^ e) = (r : ZMod p) := by
  have h := pow_mod_of_bits (p := p) (b := a) (e := e) bits he hr
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (r : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) h
  rw [ZMod.natCast_mod] at h1
  simpa using h1

private lemma dvd_mem_of_list_prod {hs : List ℕ} (hpr : ∀ q ∈ hs, q.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ hs.prod) : q ∈ hs := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hx : x.Prime := hpr x (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx
      simp [heq]
    · exact List.mem_cons_of_mem x (ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs)

private lemma prime_of_lucas {p g : ℕ} (hp2 : 2 ≤ p) (hs : List ℕ)
    (hprod : p - 1 = hs.prod) (hpr : ∀ q ∈ hs, q.Prime)
    (b1 : List ℕ)
    (hb1e : b1.foldl (fun n v => 2 * n + v) 0 = p - 1)
    (hb1r : b1.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) = 1)
    (hsub : ∀ q ∈ hs, ∃ bs : List ℕ,
      bs.foldl (fun n v => 2 * n + v) 0 = (p - 1) / q ∧
      bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · simpa using zmod_pow_eq_of_bits b1 hb1e hb1r
  · intro q hq hqd
    rw [hprod] at hqd
    have hmem := dvd_mem_of_list_prod hpr hq hqd
    obtain ⟨bs, hbse, hbsr⟩ := hsub q hmem
    intro heq
    apply hbsr
    have hpow := zmod_pow_eq_of_bits (p := p) (a := g) (e := (p - 1) / q) bs hbse rfl
    rw [heq] at hpow
    have hcast : ((bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) : ℕ) : ZMod p) =
        ((1 : ℕ) : ZMod p) := by simpa using hpow.symm
    have hlt : bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) < p := by
      rw [← pow_mod_of_bits bs hbse rfl]
      exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod ⊢
    exact hmod

private lemma prime_15329 : Nat.Prime 15329 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 479] (by decide) ?_ [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_16097 : Nat.Prime 16097 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 503] (by decide) ?_ [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_17729 : Nat.Prime 17729 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 277] (by decide) ?_ [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_33889 : Nat.Prime 33889 := by
  refine prime_of_lucas (g := 13) (by decide) [2, 2, 2, 2, 2, 3, 353] (by decide) ?_ [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_37057 : Nat.Prime 37057 := by
  refine prime_of_lucas (g := 5) (by decide) [2, 2, 2, 2, 2, 2, 3, 193] (by decide) ?_ [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_38113 : Nat.Prime 38113 := by
  refine prime_of_lucas (g := 7) (by decide) [2, 2, 2, 2, 2, 3, 397] (by decide) ?_ [1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_39233 : Nat.Prime 39233 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 613] (by decide) ?_ [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_40577 : Nat.Prime 40577 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 2, 317] (by decide) ?_ [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_43627 : Nat.Prime 43627 := by
  refine prime_of_lucas (g := 2) (by decide) [2, 3, 11, 661] (by decide) ?_ [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 0], by decide, by decide⟩

private lemma prime_64609 : Nat.Prime 64609 := by
  refine prime_of_lucas (g := 35) (by decide) [2, 2, 2, 2, 2, 3, 673] (by decide) ?_ [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_75323 : Nat.Prime 75323 := by
  refine prime_of_lucas (g := 2) (by decide) [2, 13, 2897] (by decide) ?_ [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0], by decide, by decide⟩

private lemma prime_80449 : Nat.Prime 80449 := by
  refine prime_of_lucas (g := 7) (by decide) [2, 2, 2, 2, 2, 2, 3, 419] (by decide) ?_ [1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_99233 : Nat.Prime 99233 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 7, 443] (by decide) ?_ [1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_118529 : Nat.Prime 118529 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 2, 2, 463] (by decide) ?_ [1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_122561 : Nat.Prime 122561 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 5, 383] (by decide) ?_ [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_129313 : Nat.Prime 129313 := by
  refine prime_of_lucas (g := 5) (by decide) [2, 2, 2, 2, 2, 3, 3, 449] (by decide) ?_ [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_164449 : Nat.Prime 164449 := by
  refine prime_of_lucas (g := 7) (by decide) [2, 2, 2, 2, 2, 3, 3, 571] (by decide) ?_ [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_261761 : Nat.Prime 261761 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 2, 5, 409] (by decide) ?_ [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_275393 : Nat.Prime 275393 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 13, 331] (by decide) ?_ [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_451937 : Nat.Prime 451937 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 29, 487] (by decide) ?_ [1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_686177 : Nat.Prime 686177 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 41, 523] (by decide) ?_ [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_782209 : Nat.Prime 782209 := by
  refine prime_of_lucas (g := 17) (by decide) [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 97] (by decide) ?_ [1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma elim_twenty {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hk : ∃ k ∈ ({97, 193, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 571, 613, 673} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) :
    False := by
  have h3sq : (3 : ℕ) ^ 2 ∣ n := ((hs 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by decide : (3 : ℕ) ∣ 3 ^ 2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hge2 : 2 ≤ n.factorization r := by omega
    have hsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2
    exact hr3 ((hs r).mp ⟨hrp, hr2, hsq⟩)
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set a := padicValNat 2 n
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  rcases hk with ⟨k, hkmem, hka⟩
  have ha16 : a % 16 = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
    rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h257 : 257 ∈ P := F2 257 (by norm_num) (by decide) (by simp)
    (dvd_two_pow_add_one (e0 := 8) [1, 0, 0, 0] ha16 (by decide) (by decide))
  have h43 : 43 ∈ P := F1 43 (by norm_num) (by decide) (by simp) 257 h257 (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h782209 : 782209 ∈ P := F2 782209 prime_782209 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 776) [1, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 782209 h782209 (by decide) (by decide)
    omega
  · have h37057 : 37057 ∈ P := F2 37057 prime_37057 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 1544) [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h2647 : 2647 ∈ P := F1 2647 (by norm_num) (by decide) (by simp) 37057 h37057 (by decide)
    have h331 : 331 ∈ P := F1 331 (by norm_num) (by decide) (by simp) 2647 h2647 (by decide)
    have h83 : 83 ∈ P := F1 83 (by norm_num) (by decide) (by simp) 331 h331 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 37057 h37057 83 h83 (by decide) (by decide)
    omega
  · have h17729 : 17729 ∈ P := F2 17729 prime_17729 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 2216) [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h197 : 197 ∈ P := F1 197 (by norm_num) (by decide) (by simp) 17729 h17729 (by decide)
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 197 h197 (by decide) (by decide)
    omega
  · have h40577 : 40577 ∈ P := F2 40577 prime_40577 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 2536) [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h6763 : 6763 ∈ P := F1 6763 (by norm_num) (by decide) (by simp) 40577 h40577 (by decide)
    have h19 : 19 ∈ P := F1 19 (by norm_num) (by decide) (by simp) 6763 h6763 (by decide)
    have h89 : 89 ∈ P := F1 89 (by norm_num) (by decide) (by simp) 6763 h6763 (by decide)
    have heq := F3 5 (by norm_num) (by decide) (by simp) 19 h19 89 h89 (by decide) (by decide)
    omega
  · have h275393 : 275393 ∈ P := F2 275393 prime_275393 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 2648) [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h83 : 83 ∈ P := F1 83 (by norm_num) (by decide) (by simp) 275393 h275393 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 275393 h275393 83 h83 (by decide) (by decide)
    omega
  · have h33889 : 33889 ∈ P := F2 33889 prime_33889 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 2824) [1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h3389 : 3389 ∈ P := F1 3389 (by norm_num) (by decide) (by simp) 33889 h33889 (by decide)
    have heq := F3 5 (by norm_num) (by decide) (by simp) 33889 h33889 3389 h3389 (by decide) (by decide)
    omega
  · have h122561 : 122561 ∈ P := F2 122561 prime_122561 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3064) [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 122561 h122561 (by decide) (by decide)
    omega
  · have h38113 : 38113 ∈ P := F2 38113 prime_38113 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3176) [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h19 : 19 ∈ P := F1 19 (by norm_num) (by decide) (by simp) 38113 h38113 (by decide)
    have h59 : 59 ∈ P := F1 59 (by norm_num) (by decide) (by simp) 38113 h38113 (by decide)
    have heq := F3 5 (by norm_num) (by decide) (by simp) 19 h19 59 h59 (by decide) (by decide)
    omega
  · have h261761 : 261761 ∈ P := F2 261761 prime_261761 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3272) [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h43627 : 43627 ∈ P := F1 43627 prime_43627 (by decide) (by simp) 261761 h261761 (by decide)
    have h13 : 13 ∈ P := F1 13 (by norm_num) (by decide) (by simp) 43627 h43627 (by decide)
    have h839 : 839 ∈ P := F1 839 (by norm_num) (by decide) (by simp) 43627 h43627 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 13 h13 839 h839 (by decide) (by decide)
    omega
  · have h80449 : 80449 ∈ P := F2 80449 prime_80449 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3352) [1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    exact F6 5 (by norm_num) (by decide) (by simp) 80449 h80449 (by decide)
  · have h99233 : 99233 ∈ P := F2 99233 prime_99233 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3544) [1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h149 : 149 ∈ P := F1 149 (by norm_num) (by decide) (by simp) 99233 h99233 (by decide)
    exact F6 5 (by norm_num) (by decide) (by simp) 149 h149 (by decide)
  · have h129313 : 129313 ∈ P := F2 129313 prime_129313 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3592) [1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h41 : 41 ∈ P := F1 41 (by norm_num) (by decide) (by simp) 129313 h129313 (by decide)
    have h83 : 83 ∈ P := F1 83 (by norm_num) (by decide) (by simp) 129313 h129313 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 41 h41 83 h83 (by decide) (by decide)
    omega
  · have h118529 : 118529 ∈ P := F2 118529 prime_118529 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3704) [1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h439 : 439 ∈ P := F1 439 (by norm_num) (by decide) (by simp) 118529 h118529 (by decide)
    have heq := F3 5 (by norm_num) (by decide) (by simp) 118529 h118529 439 h439 (by decide) (by decide)
    omega
  · have h15329 : 15329 ∈ P := F2 15329 prime_15329 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3832) [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h73 : 73 ∈ P := F1 73 (by norm_num) (by decide) (by simp) 15329 h15329 (by decide)
    have h37 : 37 ∈ P := F1 37 (by norm_num) (by decide) (by simp) 73 h73 (by decide)
    have h19 : 19 ∈ P := F1 19 (by norm_num) (by decide) (by simp) 37 h37 (by decide)
    have heq := F3 5 (by norm_num) (by decide) (by simp) 15329 h15329 19 h19 (by decide) (by decide)
    omega
  · have h451937 : 451937 ∈ P := F2 451937 prime_451937 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 3896) [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h75323 : 75323 ∈ P := F1 75323 prime_75323 (by decide) (by simp) 451937 h451937 (by decide)
    have h6277 : 6277 ∈ P := F1 6277 (by norm_num) (by decide) (by simp) 75323 h75323 (by decide)
    have heq := F3 43 (by norm_num) (by decide) (by simp) 257 h257 6277 h6277 (by decide) (by decide)
    omega
  · have h16097 : 16097 ∈ P := F2 16097 prime_16097 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 4024) [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h2683 : 2683 ∈ P := F1 2683 (by norm_num) (by decide) (by simp) 16097 h16097 (by decide)
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 2683 h2683 (by decide) (by decide)
    omega
  · have h686177 : 686177 ∈ P := F2 686177 prime_686177 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 4184) [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h97 : 97 ∈ P := F1 97 (by norm_num) (by decide) (by simp) 686177 h686177 (by decide)
    exact F6 7 (by norm_num) (by decide) (by simp) 97 h97 (by decide)
  · have h164449 : 164449 ∈ P := F2 164449 prime_164449 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 4568) [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    exact F6 5 (by norm_num) (by decide) (by simp) 164449 h164449 (by decide)
  · have h39233 : 39233 ∈ P := F2 39233 prime_39233 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 4904) [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h13 : 13 ∈ P := F1 13 (by norm_num) (by decide) (by simp) 39233 h39233 (by decide)
    have h503 : 503 ∈ P := F1 503 (by norm_num) (by decide) (by simp) 39233 h39233 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 13 h13 503 h503 (by decide) (by decide)
    omega
  · have h64609 : 64609 ∈ P := F2 64609 prime_64609 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 5384) [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h13 : 13 ∈ P := F1 13 (by norm_num) (by decide) (by simp) 64609 h64609 (by decide)
    have heq := F3 7 (by norm_num) (by decide) (by simp) 64609 h64609 13 h13 (by decide) (by decide)
    omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({701, 751, 757, 769} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({821, 907, 1091, 1283} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({1427, 1483, 1499, 1553, 1559, 1567} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 → padicValNat 2 n % 16 = 8 → 262 ≤ padicValNat 2 n → (∀ d,1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 944 ≠ 472 → (∀ k ∈ ({101,113,131,163,191,389,827,953,1019,1163,1319,1453,1789,1871,2003,2207,2347,2381,2473,2621,2677,2753,2791,2801,3023,3181,3187,3517,3763,3797,3947,4051,4073,4133,4331,4481,4637,4679,4733,4969} ∪ {6379,6389,6431,6469,6473,6481,6557,6569,6607,6653,6689,6691,6701,6733,6761,6791,6793,6823,6829,6833,6841,6869,6871,6883,6911,6971,6991,7001,7013,7019,7043,7057,7069,7121,7177,7321,7333,7367,7411,7537} ∪ {7577,7583,7589,7607,7639,7717,7789,7793,7823,7841,7873,7883,7949,7951,7963,8003,8009,8011,8039,8093,8123,8171,8219,8269,8291,8429,8461,8543,8563,8581,8597,8599,8609,8623,8641,8663,8689,8707,8783,8821} ∪ {8851,8861,8867,8929,8933,8951,8969,9013,9017,9029,9043,9049,9109,9127,9133,9137,9199,9221,9227,9241,9257,9283,9293,9371,9377,9397,9419,9437,9467,9479,9497,9551,9587,9593,9623,9679,9689,9719,9739,9787} ∪ {9817,9901,9929,10033,10061,10079,10103,10111,10139,10141,10163,10211,10253,10267,10273,10303,10313,10333,10337,10391,10433,10453,10459,10529,10541,10589,10597,10631,10651,10853,10883,10889,10909,10937,10939,10981,11027,11069,11087,11117} ∪ {11149,11243} ∪ {71,73,83} ∪ {79,127,137} ∪ {139,109,181} ∪ {151,199,167} ∪ {67,103,107,89,173,179,211,223,227,233,239,263} ∪ {97,193,277,317,331,353,383,397,409,419,443,449,463,479,487,503,523,571,613,673,701,751,757,769,821,907,1091,1283,1427,1483,1499,1553,1559,1567} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) → padicValNat 2 n % 48 = 8 → padicValNat 2 n % 848 ≠ 424 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => ?_⟩
  by_cases c0 : ∃ k ∈ ({97, 193, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 571, 613, 673} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · exact False.elim (elim_twenty x0 x1 c0)
  by_cases c1 : ∃ k ∈ ({701, 751, 757, 769} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h1 n x0 x1 c1
    omega
  by_cases c2 : ∃ k ∈ ({821, 907, 1091, 1283} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h2 n x0 x1 c2
    omega
  by_cases c3 : ∃ k ∈ ({1427, 1483, 1499, 1553, 1559, 1567} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h3 n x0 x1 c3
    omega
  have := h4 n x0 x1 x2 x3 x4 x5 x6 (fun k hk' => ?_) x8 x9
  · omega
  rcases Finset.mem_union.mp hk' with hold | hnew
  · exact x7 k hold
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
    rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h => c0 ⟨97, by decide, h⟩
    · exact fun h => c0 ⟨193, by decide, h⟩
    · exact fun h => c0 ⟨277, by decide, h⟩
    · exact fun h => c0 ⟨317, by decide, h⟩
    · exact fun h => c0 ⟨331, by decide, h⟩
    · exact fun h => c0 ⟨353, by decide, h⟩
    · exact fun h => c0 ⟨383, by decide, h⟩
    · exact fun h => c0 ⟨397, by decide, h⟩
    · exact fun h => c0 ⟨409, by decide, h⟩
    · exact fun h => c0 ⟨419, by decide, h⟩
    · exact fun h => c0 ⟨443, by decide, h⟩
    · exact fun h => c0 ⟨449, by decide, h⟩
    · exact fun h => c0 ⟨463, by decide, h⟩
    · exact fun h => c0 ⟨479, by decide, h⟩
    · exact fun h => c0 ⟨487, by decide, h⟩
    · exact fun h => c0 ⟨503, by decide, h⟩
    · exact fun h => c0 ⟨523, by decide, h⟩
    · exact fun h => c0 ⟨571, by decide, h⟩
    · exact fun h => c0 ⟨613, by decide, h⟩
    · exact fun h => c0 ⟨673, by decide, h⟩
    · exact fun h => c1 ⟨701, by decide, h⟩
    · exact fun h => c1 ⟨751, by decide, h⟩
    · exact fun h => c1 ⟨757, by decide, h⟩
    · exact fun h => c1 ⟨769, by decide, h⟩
    · exact fun h => c2 ⟨821, by decide, h⟩
    · exact fun h => c2 ⟨907, by decide, h⟩
    · exact fun h => c2 ⟨1091, by decide, h⟩
    · exact fun h => c2 ⟨1283, by decide, h⟩
    · exact fun h => c3 ⟨1427, by decide, h⟩
    · exact fun h => c3 ⟨1483, by decide, h⟩
    · exact fun h => c3 ⟨1499, by decide, h⟩
    · exact fun h => c3 ⟨1553, by decide, h⟩
    · exact fun h => c3 ⟨1559, by decide, h⟩
    · exact fun h => c3 ⟨1567, by decide, h⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
