import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic

-- Credit: @oglesbyn

/-!
# The nine-residue search with no unit pair difference

At a modulus with at most two distinct prime factors, two kernels of
reduction modulo a prime cover all nonunit differences. If the set
contains zero, it must lie in one of these kernels and cannot generate
the full cyclic group. The open cases are separated by whether the
modulus has exactly three distinct prime factors or more.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1

private theorem subset_left_or_right {G : Type*} [AddCommGroup G] (A : Set G)
    (K L : AddSubgroup G) (h0 : 0 ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, b - a ∈ K ∨ b - a ∈ L) :
    A ⊆ (K : Set G) ∨ A ⊆ (L : Set G) := by
  classical
  by_cases hK : A ⊆ (K : Set G)
  · exact Or.inl hK
  · obtain ⟨a, ha, haK⟩ := Set.not_subset.mp hK
    have haL : a ∈ L := (by simpa using h 0 h0 a ha : a ∈ K ∨ a ∈ L).resolve_left haK
    right
    intro b hb
    by_contra hbL
    have hbK : b ∈ K := (by simpa using h 0 h0 b hb : b ∈ K ∨ b ∈ L).resolve_right hbL
    rcases h a ha b hb with hd | hd
    · exact haK (by simpa using K.sub_mem hbK hd)
    · exact hbL (by simpa using L.add_mem hd haL)

private theorem primeKernel_proper {N p : Nat} (hp : p.Prime) (hd : p ∣ N) :
    ¬ (⊤ : AddSubgroup (ZMod N)) ≤ (ZMod.castHom hd (ZMod p)).toAddMonoidHom.ker := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  have hone := h (show (1 : ZMod N) ∈ (⊤ : AddSubgroup (ZMod N)) by simp)
  have hzero : ZMod.castHom hd (ZMod p) 1 = 0 := hone
  exact one_ne_zero (by simpa only [map_one] using hzero)

private theorem mem_primeKernel {N p : Nat} [NeZero N] (d : p ∣ N)
    (x : ZMod N) (hx : p ∣ x.val) :
    x ∈ (ZMod.castHom d (ZMod p)).toAddMonoidHom.ker := by
  change ZMod.castHom d (ZMod p) x = 0
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hx

/-- A generating set containing zero has a unit difference if the modulus has
at most two distinct prime divisors. -/
theorem exists_unit_difference {N : Nat} (hN : 1 < N) (hpcount : N.primeFactors.card ≤ 2)
    (A : Set (ZMod N)) (h0 : 0 ∈ A) (hgen : AddSubgroup.closure A = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, IsUnit (b - a) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hpm := hp.mem_primeFactors' hpd
  have hsmall : (N.primeFactors.erase p).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hpm]
    omega
  have hpq : ∃ q ∈ N.primeFactors, ∀ r ∈ N.primeFactors, r = p ∨ r = q := by
    obtain ⟨q, hq⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
    by_cases hqm : q ∈ N.primeFactors
    · refine ⟨q, hqm, fun r hr => ?_⟩
      by_cases he : r = p
      · exact Or.inl he
      · exact Or.inr (Finset.mem_singleton.mp (hq (Finset.mem_erase.mpr ⟨he, hr⟩)))
    · refine ⟨p, hpm, fun r hr => Or.inl ?_⟩
      by_contra he
      have hrq := Finset.mem_singleton.mp (hq (Finset.mem_erase.mpr ⟨he, hr⟩))
      exact hqm (hrq ▸ hr)
  obtain ⟨q, hqm, hsupport⟩ := hpq
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  by_contra hall
  have hcover : ∀ a ∈ A, ∀ b ∈ A,
      b - a ∈ (ZMod.castHom hpd (ZMod p)).toAddMonoidHom.ker ∨
      b - a ∈ (ZMod.castHom hqd (ZMod q)).toAddMonoidHom.ker := by
    intro a ha b hb
    have hnu : ¬ IsUnit (b - a) := fun hu => hall ⟨a, ha, b, hb, hu⟩
    rw [← ZMod.natCast_zmod_val (b - a), ZMod.isUnit_iff_coprime] at hnu
    obtain ⟨r, hr, hval, hrd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnu
    rcases hsupport r (hr.mem_primeFactors' hrd) with rfl | rfl
    · exact Or.inl (mem_primeKernel hpd _ hval)
    · exact Or.inr (mem_primeKernel hqd _ hval)
  rcases subset_left_or_right A _ _ h0 hcover with hsub | hsub
  · exact primeKernel_proper hp hpd (hgen ▸ (AddSubgroup.closure_le _).mpr hsub)
  · exact primeKernel_proper (Nat.prime_of_mem_primeFactors hqm) hqd
      (hgen ▸ (AddSubgroup.closure_le _).mpr hsub)

/-- Moduli with exactly three distinct prime divisors. -/
def H1 : Prop :=
  ∀ N : Nat, 256 ≤ N → N < 504 → N.primeFactors.card = 3 →
    ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
      ¬ Arxiv.«2607.08366».IsValidMod A

/-- Moduli with at least four distinct prime divisors. -/
def H2 : Prop :=
  ∀ N : Nat, 256 ≤ N → N < 504 → 4 ≤ N.primeFactors.card →
    ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
      ¬ Arxiv.«2607.08366».IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H2 := by
  intro h1 h2 N hlo hhi A hsize h0 hgen hdiff
  by_cases hp : N.primeFactors.card ≤ 2
  · obtain ⟨a, ha, b, hb, hu⟩ := exists_unit_difference (N := N) (by omega) hp A h0 hgen
    exact (hdiff a ha b hb hu).elim
  by_cases hthree : N.primeFactors.card = 3
  · exact h1 N hlo hhi hthree A hsize h0 hgen hdiff
  · exact h2 N hlo hhi (by omega) A hsize h0 hgen hdiff

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1
