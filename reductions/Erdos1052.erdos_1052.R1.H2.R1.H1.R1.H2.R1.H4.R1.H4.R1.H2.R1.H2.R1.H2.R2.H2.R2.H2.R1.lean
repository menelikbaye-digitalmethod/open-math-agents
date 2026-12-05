import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2

/-!
Write the two-adic exponent as 2*p^2*m. The exact valuation in the target
makes m odd and coprime to p. For each divisor t of m, the mixed index
p^2*t forces all nonexceptional seed factors of 4^(p^2*t)+1 into the
odd squarefree part of the unitary perfect number. That part is closed
under nonexceptional odd prime divisors of q+1. A successor divisible
by five, or by three away from q=5, is forbidden by the unitary balance.

H1 asks for a bound on the primes r whose mixed index survives this
arithmetic sieve. H2 asks for one excluded power for each fixed r.
Their bounds may depend on p. Neither hypothesis quantifies over unitary
perfect numbers. Both are outstanding arithmetic statements. The explicit factor chains
in thirty_seed_obstructions exclude thirty first indices before either
hypothesis is needed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2 (z_bounds)

def H1 : Prop :=
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 → fits p → fits (p^2) →
    ∃ B : ℕ, ∀ r : ℕ, r.Prime → 2 < r → r ≠ p → fits (p^2*r) → r ≤ B

def H2 : Prop :=
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 → fits p → fits (p^2) →
    ∀ r : ℕ, r.Prime → 2 < r → r ≠ p → ∃ t : ℕ, ¬ fits (p^2*r^(t+1))

lemma seed_closure {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=z)
    (hm : padicValNat 2 n % 4 = 2) (hd : d ∣ padicValNat 2 n / 2) :
    let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
    (fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)) d := by
  obtain ⟨hz7, _⟩ := z_bounds hz
  have hzPrime := ((hS z).mpr rfl).1
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hzPrime, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨_, _, noFive, onlyFive⟩ := setup5 hP hzPrime hz7 balance hm
  have hcore : ∀ r : ℕ, r.Prime → r ∣ z ^ n.factorization z → r ∈ ({z} : Finset ℕ) := by
    intro r hr h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hzPrime).mp (hr.dvd_of_dvd_pow h))
  obtain ⟨child, root, _⟩ := facts hP hcore balance
  have not_z {r : ℕ} (h : r ∉ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)) : r ∉ ({z} : Finset ℕ) := by
    intro hmem
    exact h ((mem_singleton.mp hmem).symm ▸ hz)
  refine ⟨_, fun q hq => ⟨noFive q hq, onlyFive q hq⟩, ?_, ?_⟩
  · intro q hq h2 he hqd
    exact root q hq h2 (not_z he) (hqd.trans (odd_half_divisor hm hd))
  · intro q hq r hr h2 he hrd
    exact child r hr h2 (not_z he) q hq hrd

lemma bound_from_support {m B : ℕ} (hm : m ≠ 0) (height : ℕ → ℕ)
    (hs : ∀ r ∈ m.primeFactors, r ≤ B)
    (he : ∀ r ∈ m.primeFactors, ¬ r^(height r+1) ∣ m) :
    m ≤ ∏ r ∈ Icc 2 B, r^(height r) := by
  calc
    m = ∏ r ∈ m.primeFactors, r^(m.factorization r) := Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ r ∈ m.primeFactors, r^(height r) := by
      apply prod_le_prod' 
      intro r hr
      have hp := Nat.prime_of_mem_primeFactors hr
      apply Nat.pow_le_pow_right hp.pos
      by_contra! h
      exact he r hr ((hp.pow_dvd_iff_le_factorization hm).mpr h)
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le'
      · intro r hr
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).two_le, hs r hr⟩
      · intro r hr _
        exact Nat.one_le_pow _ _ (by have := (mem_Icc.mp hr).1; omega)

lemma chain_end {E S : Finset ℕ} (child : ∀ q ∈ S, ∀ r : ℕ, r.Prime →
    r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S) (tail : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hprime : ∀ r ∈ tail, r.Prime ∧ r ≠ 2 ∧ r ∉ E)
    (links : (a::tail).IsChain (fun x y => y ∣ x+1)) :
    (a::tail).getLast (by simp) ∈ S := by
  induction tail generalizing a with
  | nil => simpa using ha
  | cons b rest ih =>
    obtain ⟨hdiv, htail⟩ := List.isChain_cons_cons.mp links
    obtain ⟨hb,hb2,hbE⟩ := hprime b (by simp)
    exact ih b (child a ha b hb hb2 hbE hdiv) (fun r hr => hprime r (by simp [hr])) htail

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem thirty_seed_obstructions :
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  let rows : List (ℕ × ℕ × List ℕ) := [
    (227, 5449, []), (379, 4549, []),
    (571, 2384497, [47]), (1019, 207877, [11]),
    (1091, 13093, [6547, 1637]), (1171, 13152673, [19]),
    (1483, 26071141, [13035571, 11]), (1787, 1329529, []),
    (1907, 1807837, [903919]), (1931, 8550469, []),
    (2011, 24133, [11]), (2203, 26437, [13219]),
    (2251, 837373, [5897]), (2467, 88813, [11]),
    (2579, 30949, []), (2707, 584713, [43, 11]),
    (2963, 106669, []), (3347, 321313, [59]),
    (3643, 43717, [21859]), (3779, 90697, [101]),
    (3803, 365089, []), (4003, 624469, []),
    (4259, 51109, []), (4363, 11780101, [5890051, 210359]),
    (4643, 724309, []), (5003, 19991989, []),
    (5011, 60133, [107]), (5051, 181837, [59]),
    (5683, 12752653, [80713, 40357, 17]), (5851, 351061, [257])
  ]
  ∀ w ∈ rows, ¬ fits w.1 := by
  intro E fits rows
  have primes : ∀ w ∈ rows, ∀ q ∈ w.2.1 :: w.2.2, Nat.Prime q := by
    norm_num [rows, List.forall_mem_cons]
  have cert : ∀ w ∈ rows,
      (∀ q ∈ w.2.1 :: w.2.2, q ≠ 2 ∧ q ∉ E) ∧
      w.2.1 ∣ 4 ^ w.1 + 1 ∧
      (w.2.1 :: w.2.2).IsChain (fun x y => y ∣ x+1) ∧
      (let last := (w.2.1 :: w.2.2).getLast (by simp)
       5 ∣ last+1 ∨ (3 ∣ last+1 ∧ last ≠ 5)) := by
    decide +kernel
  intro w hw hfit
  obtain ⟨S, stop, root, child⟩ := hfit
  obtain ⟨good, hroot, links, hbad⟩ := cert w hw
  have hb := good w.2.1 (by simp)
  have start := root w.2.1 (primes w hw _ (by simp)) hb.1 hb.2 hroot
  have last := chain_end child w.2.2 w.2.1 start (fun r hr =>
    ⟨primes w hw r (by simp [hr]), good r (by simp [hr])⟩) links
  have hs := stop _ last
  exact hbad.elim hs.1 (fun h => h.2 (hs.2 h.1))


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro hsupport hheight p hp hlarge h8 _ _
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  have necessary (n z : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ E)
      (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=z)
      (hm : padicValNat 2 n % 4 = 2) (hd : p^2 ∣ padicValNat 2 n/2) :
      fits p ∧ fits (p^2) :=
    ⟨seed_closure hn hz hS hm ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd),
      seed_closure hn hz hS hm hd⟩
  by_cases possible : fits p ∧ fits (p^2)
  · obtain ⟨B,hB⟩ := hsupport p hp hlarge h8 possible.1 possible.2
    let height (r : ℕ) := if h : r.Prime ∧ 2 < r ∧ r ≠ p then
      (hheight p hp hlarge h8 possible.1 possible.2 r h.1 h.2.1 h.2.2).choose else 0
    have hheight' (r : ℕ) (hr : r.Prime) (h2 : 2 < r) (hdiff : r ≠ p) :
        ¬ fits (p^2*r^(height r+1)) := by
      simpa only [height, dif_pos (show r.Prime ∧ 2 < r ∧ r ≠ p from ⟨hr,h2,hdiff⟩)] using
        (hheight p hp hlarge h8 possible.1 possible.2 r hr h2 hdiff).choose_spec
    let W := ∏ r ∈ Icc 2 B, r^(height r)
    refine ⟨2*(p^2*W), ?_⟩
    intro n hn z hz hS _ _ _ hm hd hn3
    obtain ⟨m, hhalf⟩ := hd
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [Nat.mul_zero] at hhalf
      omega
    have hodd : Odd m := Nat.Odd.of_mul_right
      (show Odd (p^2*m) by rw [← hhalf, Nat.odd_iff]; omega)
    have hprime (r : ℕ) (hr : r ∈ m.primeFactors) : r.Prime ∧ 2 < r ∧ r ≠ p := by
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      have hnot : ¬ 2 ∣ m := (Nat.not_even_iff_odd.mpr hodd) ∘ even_iff_two_dvd.mpr
      refine ⟨hpr, lt_of_le_of_ne hpr.two_le (fun h => hnot (h ▸ hrd)), ?_⟩
      rintro rfl
      apply hn3
      rw [hhalf, pow_succ]
      exact Nat.mul_dvd_mul_left _ hrd
    have hfit (d : ℕ) (h : d ∣ m) : fits (p^2*d) :=
      seed_closure hn hz hS hm (hhalf ▸ Nat.mul_dvd_mul_left _ h)
    have hw : m ≤ W := by
      apply bound_from_support hm0
      · intro r hr
        obtain ⟨hpr,h2,hne⟩ := hprime r hr
        exact hB r hpr h2 hne (hfit r (Nat.dvd_of_mem_primeFactors hr))
      · intro r hr hd
        obtain ⟨hpr,h2,hne⟩ := hprime r hr
        exact hheight' r hpr h2 hne (hfit _ hd)
    have hle := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (p^2) hw)
    change padicValNat 2 n ≤ 2*(p^2*W)
    omega
  · refine ⟨0, ?_⟩
    intro n hn z hz hS _ _ _ hm hd _
    exact (possible (necessary n z hn hz hS hm hd)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
