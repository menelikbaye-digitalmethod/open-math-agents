import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
Every prime counted by the parent is 7 modulo 8, so it cannot divide the
varying factor 2^a + 1. Except for prime factors of the fixed core divisor
sum, it must divide 1 + s for a larger prime s in S.

Write 1 + s = m * q. If m has an odd prime divisor, each fixed m accounts
for at most c possible q, uniformly in a and S. Thus an arbitrary finite
initial range of mixed multipliers can be discarded. For powers of two,
primality of s fixes the exponent modulo 4 from the residue of q modulo 5.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide two_pow_mod_three two_pow_mod_five)

/-- Bound jumps with a larger prime whose shift is a power of two times q,
with the two admissible residue patterns. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        1 + s = 2 ^ j * q ∧
        ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))).card ≤ K

/-- Bound the jumps with a mixed multiplier above some cutoff depending on c. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
        L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q)).card ≤ K

/-- A prime that is 7 modulo 8 divides no number of the form 2^a + 1. -/
lemma seed_avoid_seven (a q : ℕ) (hq : q.Prime) (h8 : q % 8 = 7) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have he : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 (he ▸ hs.pow a)
  omega

lemma larger_source {S : Finset ℕ} {a c U q : ℕ} (hq : q.Prime)
    (h8 : q % 8 = 7) (hqS : q ∈ S) (hp : ∀ s ∈ S, s.Prime) (hU : ¬ q ∣ U)
    (hbal : (2 ^ a + 1) * U * (∏ s ∈ S, (1 + s)) =
      2 * (2 ^ a * c) * (∏ s ∈ S, s)) :
    ∃ s ∈ S, 2 * q ≤ 1 + s ∧ q ∣ 1 + s := by
  have hprod : q ∣ ∏ s ∈ S, s := Finset.dvd_prod_of_mem id hqS
  have hd := dvd_mul_of_dvd_right hprod (2 * (2 ^ a * c))
  rw [← hbal] at hd
  have hleft : ¬ q ∣ (2 ^ a + 1) * U := fun h =>
    hU ((hq.dvd_mul.mp h).resolve_left (seed_avoid_seven a q hq h8))
  obtain ⟨s, hs, hqs⟩ := (hq.prime.dvd_finsetProd_iff _).1 ((hq.dvd_mul.mp hd).resolve_left hleft)
  refine ⟨s, hs, ?_, hqs⟩
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + s) hqs
  have hodd := (hp s hs).eq_two_or_odd.resolve_left (by omega)
  have hne : 1 + s ≠ q := by omega
  obtain ⟨k, hk⟩ := hqs
  have hk2 : 2 ≤ k := by
    by_contra! hk2
    interval_cases k <;> simp_all
  simpa [hk, Nat.mul_comm] using Nat.mul_le_mul_left q hk2

/-- Factor the prime-power contributions from 2 and from the odd core. -/
lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

/-- Each fixed multiplier with a nontrivial odd part accounts for at most c primes. -/
lemma mixed_fiber_bound {S : Finset ℕ} {c : ℕ} (k : ℕ) (hc : c ≠ 0)
    (hp : ∀ s ∈ S, s.Prime)
    (hbal : (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s) :
    (S.filter (fun q => 0 < k ∧ ordCompl[2] k ≠ 1 ∧ k * q - 1 ∈ S)).card ≤ c := by
  classical
  by_cases hk : 0 < k
  · by_cases hmix : ordCompl[2] k ≠ 1
    · let p := (ordCompl[2] k).minFac
      have hpprime : p.Prime := Nat.minFac_prime hmix
      have hpodd : ¬ 2 ∣ p := fun hd =>
        Nat.not_dvd_ordCompl Nat.prime_two hk.ne' (hd.trans (Nat.minFac_dvd _))
      have hpk : p ∣ k := (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd k 2)
      let F := S.filter (fun q => 0 < k ∧ ordCompl[2] k ≠ 1 ∧ k * q - 1 ∈ S)
      let D := S.filter (fun s => p ∣ ordCompl[2] (1 + s))
      have hmap : Set.MapsTo (fun q => k*q-1) (F : Set ℕ) (D : Set ℕ) := by
        intro q hq
        obtain ⟨hqS, _, _, hsq⟩ := Finset.mem_filter.mp hq
        have hpos := Nat.mul_pos hk (hp q hqS).pos
        have he : 1 + (k*q-1) = k*q := by omega
        exact Finset.mem_filter.mpr ⟨hsq, Nat.dvd_ordCompl_of_dvd_not_dvd
          (he ▸ dvd_mul_of_dvd_left hpk q) hpodd⟩
      have hinj : Set.InjOn (fun q => k*q-1) (F : Set ℕ) := by
        intro x hx y hy he
        have hxpos := Nat.mul_pos hk (hp x (Finset.mem_filter.mp hx).1).pos
        have hypos := Nat.mul_pos hk (hp y (Finset.mem_filter.mp hy).1).pos
        exact Nat.eq_of_mul_eq_mul_left hk (by dsimp at he; omega)
      have hcard : F.card ≤ D.card := Finset.card_le_card_of_injOn _ hmap hinj
      have hcap := demand_budget hc hp
        (fun s (_ : s ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne') hbal hpprime
      change D.card ≤ _ at hcap
      have hlt := Nat.factorization_lt p hc
      change F.card ≤ c
      split_ifs at hcap <;> omega
    · simp [hmix]
  · simp [hk]

lemma child_residues {q : ℕ} (hv : (1 + q).factorization 2 % 4 = 3)
    (hr : ordCompl[2] (1+q) % 5 = 1 ∨ ordCompl[2] (1+q) % 5 = 3) :
    q % 5 = 2 ∨ q % 5 = 3 := by
  have hs := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  change 2 ^ (1+q).factorization 2 * ordCompl[2] (1+q) = 1+q at hs
  have h := congrArg (fun n : ℕ => n % 5) hs
  change (2 ^ (1+q).factorization 2 * ordCompl[2] (1+q)) % 5 = (1+q) % 5 at h
  rw [Nat.mul_mod, (two_pow_mod_five _).2 hv] at h
  rcases hr with hr | hr <;> rw [hr] at h <;> omega

lemma dyadic_pattern {q s j : ℕ} (hs : s.Prime) (hbig : 5 < s) (hq3 : q % 3 = 1)
    (hq5 : q % 5 = 2 ∨ q % 5 = 3) (he : 1 + s = 2 ^ j * q) :
    (q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3) := by
  have hn (p : ℕ) (hp : 1 < p) (hle : p ≤ 5) : s % p ≠ 0 := by
    intro h
    have := (hs.dvd_iff_eq (by omega : p ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hn3 := hn 3 (by decide) (by decide)
  have hn5 := hn 5 (by decide) (by decide)
  have h3 : (1+s)%3 = (2^j*q)%3 := congrArg (fun n : ℕ => n%3) he
  rw [Nat.mul_mod, two_pow_mod_three, hq3] at h3
  have hu : j % 2 ≠ 0 := by intro h; simp [h] at h3; omega
  have h5 : (1+s)%5 = (2^j*q)%5 := congrArg (fun n : ℕ => n%5) he
  rw [Nat.mul_mod] at h5
  rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj | hj
  · rw [(two_pow_mod_five _).1 hj] at h5
    rcases hq5 with h | h
    · exact Or.inl ⟨h, hj⟩
    · rw [h] at h5; omega
  · rw [(two_pow_mod_five _).2 hj] at h5
    rcases hq5 with h | h
    · rw [h] at h5; omega
    · exact Or.inr ⟨h, hj⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2 := by
  classical
  intro hpure hmixed c hc hpower
  obtain ⟨K₁, hK₁⟩ := hpure c hc hpower
  obtain ⟨L, K₂, hK₂⟩ := hmixed c hc hpower
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨U.primeFactors.card + K₁ + K₂ + (L+1)*c, ?_⟩
  intro a S b u ha hfour hsub hprimes hbal
  let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
  let P := T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        1 + s = 2 ^ j * q ∧
        ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))
  let R := T.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
        L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q)
  let F := fun m : ℕ => S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m*q-1 ∈ S)
  let X := (Finset.range (L+1)).biUnion F
  have hP : P.card ≤ K₁ := hK₁ a S ha hfour hsub hprimes hbal
  have hR : R.card ≤ K₂ := hK₂ a S ha hfour hsub hprimes hbal
  have hp : ∀ s ∈ S, s.Prime := fun s hs => (hprimes s hs).1
  have hodd := odd_demands_divide hbal
  have hF (m : ℕ) : (F m).card ≤ c := mixed_fiber_bound m hc.pos.ne' hp hodd
  have hX : X.card ≤ (L+1)*c := by
    calc X.card ≤ ∑ m ∈ Finset.range (L+1), (F m).card := Finset.card_biUnion_le
         _ ≤ ∑ _m ∈ Finset.range (L+1), c := Finset.sum_le_sum fun m _ => hF m
         _ = _ := by simp
  have hsplit : (2 ^ a + 1) * U * (∏ s ∈ S, (1+s)) =
      2 * (2^a*c) * (∏ s ∈ S, s) := by
    change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = _ at hbal
    rwa [split_core (a := a) (by omega) hc] at hbal
  have hUpos : 0 < U := Finset.prod_pos fun p _ => by omega
  have hcover : T ⊆ U.primeFactors ∪ (P ∪ (R ∪ X)) := by
    intro q hqT
    obtain ⟨hqS, _, h32, hv, _, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    have hq := hp q hqS
    have h8 : q % 8 = 7 := by omega
    by_cases hU : q ∣ U
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq, hU, hUpos.ne'⟩)
    apply Finset.mem_union_right
    obtain ⟨s, hsS, hlarge, hdiv⟩ := larger_source hq h8 hqS hp hU hsplit
    obtain ⟨m, hm⟩ := hdiv
    have he : 1+s = m*q := by simpa only [Nat.mul_comm q m] using hm
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
    by_cases hmix : ordCompl[2] m = 1
    · have hmj := Nat.ordProj_mul_ordCompl_eq_self m 2
      rw [hmix, mul_one] at hmj
      have hdy : 1+s = 2 ^ m.factorization 2 * q :=
        he.trans (congrArg (fun t => t * q) hmj.symm)
      have pat := dyadic_pattern (hp s hsS) (by omega) hq3 (child_residues hv hr5) hdy
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, s, hsS, _, hdy, pat⟩)
    apply Finset.mem_union_right
    by_cases hfar : L < m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, s, hsS, m, hfar, hmix, he⟩)
    apply Finset.mem_union_right
    have hs' : m*q - 1 = s := by omega
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hqS, hmpos, hmix, hs' ▸ hsS⟩⟩
  have ht := Finset.card_le_card hcover
  have ha₁ := Finset.card_union_le U.primeFactors (P ∪ (R ∪ X))
  have ha₂ := Finset.card_union_le P (R ∪ X)
  have ha₃ := Finset.card_union_le R X
  change T.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1
