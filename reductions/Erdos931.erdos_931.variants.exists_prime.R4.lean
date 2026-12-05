import FormalConjectures.ErdosProblems.«931»

/-!
Reduction for Erdős Problem 931 by @aptimass.

Shrink the earlier block from either end as long as it keeps the support of
the later block and its length is at least the later length. For a minimal
block of unequal length ending at t, its length minus one is the maximum
of t modulo the primes in the later support. The final entry also has a
prime divisor strictly larger than this maximum. Thus the unequal case
requires just one candidate interval for each choice of the final entry.
-/

open Finset
namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R4

private theorem nonzero_block (n k : ℕ) : (∏ i ∈ Icc 1 k, (n+i)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => by have := (mem_Icc.mp hi).1; omega

private theorem mem_block (n k p : ℕ) :
    p ∈ (∏ i ∈ Icc 1 k, (n+i)).primeFactors ↔
      p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ p ∣ n+i := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨i, hi, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact ⟨hp, i, (mem_Icc.mp hi).1, (mem_Icc.mp hi).2, hd⟩
  · rintro ⟨hp, i, hi, hk, hd⟩
    exact ⟨hp, hd.trans (dvd_prod_of_mem (fun i => n+i) (mem_Icc.mpr ⟨hi,hk⟩)),
      nonzero_block n k⟩

private theorem end_residue {p n a i : ℕ} (hi : i ≤ a) (hd : p ∣ n+i) :
    (n+a) % p = (a-i) % p := by
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (a-i)
  change n+a ≡ a-i [MOD p]
  simpa only [show n+i+(a-i) = n+a by omega, Nat.zero_add] using he

/-- The equal-length case only compares prime divisors larger than the length. -/
def H1 : Prop :=
  ∀ k n m : ℕ, 3 ≤ k → n+k ≤ m →
    (∀ p : ℕ, p.Prime → k < p →
      ((p ∣ ∏ i ∈ Icc 1 k, (n+i)) ↔ (p ∣ ∏ j ∈ Icc 1 k, (m+j)))) →
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ m

/-- For an unequal minimal window, t and the later block determine both
earlier endpoints. It suffices to test a single inclusion of supports. -/
def H2 : Prop :=
  ∀ b m t : ℕ, 3 ≤ b → t ≤ m →
    let S := (∏ j ∈ Icc 1 b, (m+j)).primeFactors
    let r := S.sup (fun p => t % p)
    b ≤ r → r < t → (∃ q ∈ S, r < q ∧ q ∣ t) →
    (∀ x ∈ Icc (t-r) t, x.primeFactors ⊆ S) →
    ∃ p : ℕ, p.Prime ∧ t-(r+1) ≤ p ∧ p ≤ m

theorem main : H1 → H2 → type_of% @Erdos931.erdos_931.variants.exists_prime := by
  intro equal window a b n m hab hb ho hs
  induction a using Nat.strong_induction_on generalizing n with
  | h a ih =>
    let S := (∏ j ∈ Icc 1 b, (m+j)).primeFactors
    by_cases h : a = b
    · subst a
      apply equal b n m hb ho
      intro p hp _
      have hx := Finset.ext_iff.mp hs p
      simpa [Nat.mem_primeFactors, hp, nonzero_block] using hx
    change (∏ i ∈ Icc 1 a, (n+i)).primeFactors = S at hs
    have ha : b ≤ a-1 := by omega
    have hlt : a-1 < a := by omega
    by_cases hl : (∏ i ∈ Icc 1 (a-1), (n+1+i)).primeFactors = S
    · obtain ⟨p,hp,lo,up⟩ := ih (a-1) hlt (n+1) ha (by omega) hl
      exact ⟨p,hp,by omega,up⟩
    by_cases hr : (∏ i ∈ Icc 1 (a-1), (n+i)).primeFactors = S
    · exact ih (a-1) hlt n ha (by omega) hr
    have incL : (∏ i ∈ Icc 1 (a-1), (n+1+i)).primeFactors ⊆ S := by
      intro p hp
      rw [← hs]
      obtain ⟨hp,i,hi,hk,hd⟩ := (mem_block (n+1) (a-1) p).mp hp
      exact (mem_block n a p).mpr ⟨hp,i+1,by omega,by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hd⟩
    have incR : (∏ i ∈ Icc 1 (a-1), (n+i)).primeFactors ⊆ S := by
      intro p hp
      rw [← hs]
      obtain ⟨hp,i,hi,hk,hd⟩ := (mem_block n (a-1) p).mp hp
      exact (mem_block n a p).mpr ⟨hp,i,hi,by omega,hd⟩
    obtain ⟨p,hpS,hpL⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨incL,hl⟩)
    obtain ⟨q,hqS,hqR⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨incR,hr⟩)
    have locate (z : ℕ) (hz : z ∈ S) := (mem_block n a z).mp (hs.symm ▸ hz)
    obtain ⟨hpp,i,hi,hk,hpi⟩ := locate p hpS
    obtain ⟨hqp,j,hj,hj',hqj⟩ := locate q hqS
    have onlyL (u : ℕ) (hu : 2 ≤ u) (hv : u ≤ a) (hd : p ∣ n+u) : False :=
      hpL ((mem_block (n+1) (a-1) p).mpr ⟨hpp,u-1,by omega,by omega,by
        rwa [show n+1+(u-1) = n+u by omega]⟩)
    have onlyR (u : ℕ) (hu : 1 ≤ u) (hv : u < a) (hd : q ∣ n+u) : False :=
      hqR ((mem_block n (a-1) q).mpr ⟨hqp,u,hu,by omega,hd⟩)
    have hi1 : i = 1 := by by_contra hn; exact onlyL i (by omega) hk hpi
    have hja : j = a := by by_contra hn; exact onlyR j hj (by omega) hqj
    subst i
    subst j
    have hpa : a ≤ p := by
      by_contra! hp
      have := hpp.pos
      exact onlyL (1+p) (by omega) (by omega) (by
        simpa only [Nat.add_assoc] using Nat.dvd_add hpi (dvd_refl p))
    have hqa : a ≤ q := by
      by_contra! hq
      have := hqp.pos
      exact onlyR (a-q) (by omega) (by omega) (by
        simpa only [show n+a-q = n+(a-q) by omega] using Nat.dvd_sub hqj (dvd_refl q))
    have radius : S.sup (fun z => (n+a) % z) = a-1 := by
      apply Nat.le_antisymm
      · apply Finset.sup_le
        intro z hz
        obtain ⟨_,u,hu,hv,hd⟩ := locate z hz
        rw [end_residue hv hd]
        exact (Nat.mod_le _ _).trans (by omega)
      · have hmod : (n+a) % p = a-1 := by
          rw [end_residue (i := 1) (by omega) hpi, Nat.mod_eq_of_lt (by omega)]
        exact hmod ▸ (Finset.le_sup (f := fun z => (n+a) % z) hpS)
    have hw := window b m (n+a) hb ho
    dsimp only at hw
    rw [show (∏ j ∈ Icc 1 b, (m+j)).primeFactors = S from rfl] at hw
    rw [radius] at hw
    obtain ⟨z,hz,lo,up⟩ := hw ha (by omega) ⟨q,hqS,by omega,hqj⟩ (by
      intro x hx z hz
      obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hz
      rw [← hs]
      exact (mem_block n a z).mpr ⟨hp,x-n,by omega,by omega,by rwa [show n+(x-n)=x by omega]⟩)
    exact ⟨z,hz,by omega,up⟩

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R4
