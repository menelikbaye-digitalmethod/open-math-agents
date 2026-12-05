import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

/-!
For a fixed odd prime q, a divisor of the seed at level j is forced into n
whenever q^j divides the odd part of its binary exponent. Outside the repeated
primes, every forced prime p occurs once, so p+1 divides 2n. A chain ending
at a square below the weight bound is therefore impossible.

H1 asks for a chain avoiding one prescribed finite set of exceptions at a
time. H2 turns this into a bound uniform in the exceptional set. At s=6 and
q=3, three explicit chains settle every case with at most two exceptions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

private theorem chain_impossible {n seed threshold : ℕ} {C S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (bounds : ∀ b ∈ S, threshold ≤ 4*b)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hd : Disjoint C S) (root : ∃ r ∈ C, r ∣ seed)
    (step : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ ((∃ b : ℕ, b.Prime ∧ b ≠ 2 ∧ 4*b < threshold ∧ b^2 ∣ p+1) ∨ ∃ r ∈ C, r < p ∧ r ∣ p+1))
    (forced : ∀ r ∈ C, r ∣ seed → r ∣ n) : False := by
  classical
  let A := C.filter (fun p => p ∣ n)
  obtain ⟨r, hr, hdiv⟩ := root
  have hA : A.Nonempty := ⟨r, mem_filter.mpr ⟨hr, forced r hr hdiv⟩⟩
  let p := A.min' hA
  obtain ⟨hpC, hpn⟩ := mem_filter.mp (show p ∈ A from min'_mem _ _)
  obtain ⟨hp, hp2, next⟩ := step p hpC
  have hn0 := hn.2.ne'
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hthin : n.factorization p = 1 := by
    by_contra h
    have hd2 := (hp.pow_dvd_iff_le_factorization hn0).2 (by omega : 2 ≤ n.factorization p)
    exact disjoint_left.mp hd hpC ((hS p).2 ⟨hp,hp2,hd2⟩)
  have successor : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩
    simpa only [hthin, pow_one, Nat.add_comm 1 p] using
      (dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hm)
  rcases next with stop | ⟨r, hr, hlt, hdv⟩
  · obtain ⟨b, pb, hb2, small, square⟩ := stop
    have coprime := (Nat.coprime_primes pb Nat.prime_two).mpr hb2
    have bn : b^2 ∣ n := (coprime.pow_left 2).dvd_of_dvd_mul_left (square.trans successor)
    exact (Nat.not_le_of_lt small) (bounds b ((hS b).2 ⟨pb,hb2,bn⟩))
  · have prime := (step r hr).1
    have ne := (step r hr).2.1
    have hrn := (prime.dvd_mul.mp (hdv.trans successor)).resolve_left
      (fun d => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
    have := min'_le A r (mem_filter.mpr ⟨hr,hrn⟩)
    exact (Nat.not_le_of_lt hlt) this

/-- At most two exceptional primes cannot meet three disjoint chains. -/
private theorem one_disjoint {A B C S : Finset ℕ} (h : S.card ≤ 2)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    Disjoint A S ∨ Disjoint B S ∨ Disjoint C S := by
  classical
  by_contra! fail
  obtain ⟨a,ha,as'⟩ := Finset.not_disjoint_iff.mp fail.1
  obtain ⟨b,hb,bs⟩ := Finset.not_disjoint_iff.mp fail.2.1
  obtain ⟨c,hc,cs⟩ := Finset.not_disjoint_iff.mp fail.2.2
  have a_b : a ≠ b := fun eq => disjoint_left.mp ab ha (eq ▸ hb)
  have a_c : a ≠ c := fun eq => disjoint_left.mp ac ha (eq ▸ hc)
  have b_c : b ≠ c := fun eq => disjoint_left.mp bc hb (eq ▸ hc)
  have sub : ({a,b,c} : Finset ℕ) ⊆ S := insert_subset as' (insert_subset bs (singleton_subset_iff.mpr cs))
  have lower := card_le_card sub
  simp [a_b,a_c,b_c] at lower
  omega

set_option maxRecDepth 32768 in
/-- For s=6 and q=3 the levels 2, 4 and 5 give three disjoint chains.
Their final successors are divisible by the squares of 3, 5 and 11. -/
private theorem three_layers (κ : ℕ) (S : Finset ℕ) (card : S.card ≤ 2) :
    ∃ j ≤ 5, ∃ C : Finset ℕ, Disjoint C S ∧
      (∃ r ∈ C, r ∣ 2 ^ (2 ^ 6 * 3 ^ j) + 1) ∧
      ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧
        ((∃ b : ℕ, b.Prime ∧ b ≠ 2 ∧ 4*b < 2101*κ+6299 ∧ b^2 ∣ p+1) ∨
          ∃ r ∈ C, r < p ∧ r ∣ p+1) := by
  classical
  obtain h | h | h := one_disjoint (A := {17047297,3727,233}) (B := {5038849})
    (C := {1990657,995329,241}) card (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,{17047297,3727,233},h,⟨17047297,by decide, Nat.dvd_of_mod_eq_zero (by decide +kernel)⟩,?_⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num,by decide,Or.inr ⟨3727,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,by decide,Or.inr ⟨233,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,by decide,Or.inl ⟨3,by norm_num,by decide,by omega,by decide⟩⟩
  · refine ⟨4,by decide,{5038849},h,⟨5038849,by decide, Nat.dvd_of_mod_eq_zero (by decide +kernel)⟩,?_⟩
    intro p hp
    simp only [mem_singleton] at hp
    subst p
    exact ⟨by norm_num,by decide,Or.inl ⟨5,by norm_num,by decide,by omega,by decide⟩⟩
  · refine ⟨5,by decide,{1990657,995329,241},h,⟨1990657,by decide, Nat.dvd_of_mod_eq_zero (by decide +kernel)⟩,?_⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num,by decide,Or.inr ⟨995329,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,by decide,Or.inr ⟨241,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,by decide,Or.inl ⟨11,by norm_num,by decide,by omega,by decide⟩⟩

/-- In the tower of binary seeds, find a finite prime chain avoiding a prescribed
set of possible repeated primes. The small end forces a prime square below the weight bound. -/
def H1 : Prop :=
  ∀ s c κ q : ℕ, 2 ≤ s → 0 < κ → c ≤ (Nat.fermatNumber s).primeFactors.sup id →
    2101 * κ + 6299 ≤ 4 * c → q.Prime → q ≠ 2 → (s = 6 → q = 3 → 3 ≤ κ) →
    ∀ D : Finset ℕ, D.card ≤ κ - 1 →
      (∀ p ∈ D, p.Prime ∧ 2101 * κ + 6299 ≤ 4*p) →
      ∃ j : ℕ, ∃ C : Finset ℕ, c ∉ C ∧ Disjoint C D ∧
        (∃ r ∈ C, r ∣ 2 ^ (2 ^ s * q ^ j) + 1) ∧
        ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧
          ((∃ b : ℕ, b.Prime ∧ b ≠ 2 ∧ 4*b < 2101*κ+6299 ∧ b^2 ∣ p+1) ∨ ∃ r ∈ C, r < p ∧ r ∣ p + 1)

/-- A family of finite sets which avoids each admissible set of at most k
exceptions already does this at bounded indices, uniformly over the exceptions. -/
def H2 : Prop :=
  ∀ (k : ℕ) (allowed : ℕ → Prop) (G : ℕ → Finset ℕ → Prop),
    (∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) →
      ∃ j C, G j C ∧ Disjoint C D) →
    ∃ B : ℕ, ∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) →
      ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro arithmetic uniform s c κ q
  let allowed (p : ℕ) := p.Prime ∧ 2101 * κ + 6299 ≤ 4*p
  let G (j : ℕ) (C : Finset ℕ) := c ∉ C ∧
    (∃ r ∈ C, r ∣ 2 ^ (2 ^ s * q ^ j) + 1) ∧
    ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ ((∃ b : ℕ, b.Prime ∧ b ≠ 2 ∧ 4*b < 2101*κ+6299 ∧ b^2 ∣ p+1) ∨ ∃ r ∈ C, r < p ∧ r ∣ p+1)
  let eligible := 2 ≤ s ∧ 0 < κ ∧ c ≤ (Nat.fermatNumber s).primeFactors.sup id ∧
    2101 * κ + 6299 ≤ 4 * c ∧ q.Prime ∧ q ≠ 2
  let atLevel (B : ℕ) := ∀ D : Finset ℕ, D.card ≤ κ-1 → (∀ p ∈ D, allowed p) →
    ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C D
  have levels (h : eligible) : ∃ B : ℕ, atLevel B := by
    apply uniform (κ-1) allowed G
    intro D card ok
    by_cases known : s = 6 ∧ q = 3 ∧ κ ≤ 2
    · obtain ⟨rfl,rfl,small⟩ := known
      have count : (insert c D).card ≤ 2 := (card_insert_le ..).trans (by omega)
      obtain ⟨j,_,C,avoid,root,step⟩ := three_layers κ (insert c D) count
      have anchor : c ∉ C := fun hc => disjoint_left.mp avoid hc (mem_insert_self ..)
      exact ⟨j,C,⟨anchor,root,step⟩,avoid.mono_right (subset_insert ..)⟩
    · obtain ⟨j,C,hc,hd,hr,hs⟩ := arithmetic s c κ q h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (by intro es eq; by_contra! small; exact known ⟨es,eq,by omega⟩) D card ok
      exact ⟨j,C,⟨hc,hr,hs⟩,hd⟩
  let B := if h : eligible then (levels h).choose else 0
  have hB (h : eligible) : atLevel B := by
    simpa [B,h] using (levels h).choose_spec
  refine ⟨B, ?_⟩
  intro n a u hs hn _ S mem sizes budget ge four _ odd _ _ _ P _ _ _ lift hc card cap wt hq e he
  by_contra! too_large
  have q2 : q ≠ 2 := by
    rintro rfl
    have dv := (dvd_pow_self 2 (by omega : e ≠ 0)).trans he
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
  have sl : 2 ≤ s := by
    rw [← hs]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).mp four
  have κpos : 0 < κ := card ▸ card_pos.mpr ⟨c,hc⟩
  have bounds (p : ℕ) (h : p ∈ S) : 2101*κ+6299 ≤ 4*p := by
    rw [← card]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1.weight sizes budget h
  obtain ⟨j,hj,C,hG,dis⟩ := hB ⟨sl,κpos,cap,wt,hq,q2⟩ (S.erase c)
    (by rw [card_erase_of_mem hc,card])
    (fun p hp => by
      have hmem := mem_of_mem_erase hp
      exact ⟨((mem p).mp hmem).1, bounds p hmem⟩)
  obtain ⟨hcC,root,step⟩ := hG
  have separate : Disjoint C S := disjoint_left.mpr (fun {p} hC hS => by
    have ne : p ≠ c := fun eq => hcC (eq ▸ hC)
    exact disjoint_left.mp dis hC (mem_erase.mpr ⟨ne,hS⟩))
  obtain ⟨k,hk⟩ := (pow_dvd_pow q (by omega : j ≤ e)).trans he
  apply chain_impossible hn bounds mem separate root step
  intro r hr hdiv
  have prime := (step r hr).1
  have nz : 2^(2^s*q^j)+1 ≠ 0 := by positivity
  have hrpf := Nat.mem_primeFactors.mpr ⟨prime,hdiv,nz⟩
  have key := (lift (q^j) k hk.symm r hrpf).1
  have pos := prime.factorization_pos_of_dvd nz hdiv
  exact Nat.dvd_of_factorization_pos (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
