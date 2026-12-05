import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1
import Mathlib

/-!
# One prime in a polynomial with decreasing positive coefficients

Translate the input past any prescribed cutoff. The Chinese remainder theorem
makes the constant coefficient prime to the degree factorial. At the same time,
successive coefficients strictly decrease because their differences, as functions
of the shift, have positive leading coefficients. It remains to find one prime
value for such a quadratic or for such a polynomial of higher degree.
-/

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2
-- Credit: @Katsurado

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

open Polynomial Filter

private theorem good_shift (f : ℤ[X]) (hs : SchinzelCondition {f}) (D B : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ p : ℕ, p.Prime → p ≤ D → ¬ (p : ℤ) ∣ f.eval (a : ℤ) := by
  classical
  let r (p : ℕ) := if h : p.Prime then Classical.choose (hs p h) else 0
  have hr (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ f.eval (r p : ℤ) := by
    simpa only [r, dif_pos hp] using (Classical.choose_spec (hs p hp)) f (Finset.mem_singleton_self f)
  have hn : ∀ p ∈ Nat.primesLE D, (id p : ℕ) ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : Set.Pairwise (Nat.primesLE D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hne
  obtain ⟨w, hw⟩ := Nat.chineseRemainderOfFinset r id (Nat.primesLE D) hn hpair
  let a := w + (B+1) * D.factorial
  refine ⟨a, ?_, ?_⟩
  · have hm : (B+1)*1 ≤ (B+1)*D.factorial :=
      Nat.mul_le_mul_left _ (Nat.factorial_pos D)
    dsimp [a]
    omega
  · intro p hp hpD hbad
    have hz : (B+1)*D.factorial ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpD) _)
    have haw : a ≡ w [MOD p] := by simpa [a] using hz.add_left w
    have har : a ≡ r p [MOD p] := haw.trans (hw p (Nat.mem_primesLE.mpr ⟨hpD,hp⟩))
    have hdiff := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr har)
    have heval := hdiff.trans (sub_dvd_eval_sub ((r p : ℕ) : ℤ) (a : ℤ) f)
    apply hr p hp
    simpa only [sub_add_cancel] using dvd_add heval hbad

private theorem eventually_pos (f : ℤ[X]) (hd : 0 < f.natDegree) (hc : 0 < f.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
  let g := f.map (Int.castRingHom ℝ)
  have hdg : g.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hcg : g.leadingCoeff = (f.leadingCoeff : ℝ) := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
  have ht := (g.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (hdg ▸ hd)) (by rw [hcg]; exact_mod_cast hc.le)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  change 0 < g.eval (n : ℝ) at hn
  have he : g.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) :=
    eval_natCast_map (Int.castRingHom ℝ) f n
  rw [he] at hn
  exact_mod_cast hn

private theorem decreasing (f : ℤ[X]) (hc : 0 < f.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin f.natDegree,
      (taylor (n : ℤ) f).coeff (i.val+1) < (taylor (n : ℤ) f).coeff i.val := by
  apply eventually_all.mpr
  intro i
  let h := hasseDeriv i.val f
  let j := hasseDeriv (i.val+1) f
  have htop : 0 < h.coeff (f.natDegree-i.val) := by
    rw [show h = hasseDeriv i.val f from rfl, hasseDeriv_coeff, Nat.sub_add_cancel i.isLt.le]
    exact mul_pos (by exact_mod_cast Nat.choose_pos i.isLt.le) hc
  have hd : h.natDegree = f.natDegree-i.val :=
    le_antisymm (natDegree_hasseDeriv_le _ _) (le_natDegree_of_ne_zero htop.ne')
  have hj : j.natDegree ≤ f.natDegree-(i.val+1) := natDegree_hasseDeriv_le _ _
  have small : j.natDegree < h.natDegree := by have := i.isLt; omega
  have hdiff := natDegree_sub_eq_left_of_natDegree_lt small
  have hdeg : 0 < (h-j).natDegree := by omega
  have hlead : 0 < (h-j).leadingCoeff := by
    rw [leadingCoeff, hdiff, coeff_sub, coeff_eq_zero_of_natDegree_lt small, sub_zero, hd]
    exact htop
  filter_upwards [eventually_pos (h-j) hdeg hlead] with n hn
  rw [eval_sub] at hn
  simpa only [taylor_coeff] using (sub_pos.mp hn)

/-- One prime value for an irreducible quadratic with decreasing positive
coefficients and odd constant coefficient. -/
def H1 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    ∃ k : ℕ, (g.eval (k : ℤ)).natAbs.Prime

/-- In higher degrees the finite local test concerns the constant coefficient
only and only primes at most the degree. -/
def H2 : Prop :=
  ∀ g : ℤ[X], 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ k : ℕ, (g.eval (k : ℤ)).natAbs.Prime

theorem main : H1 → H2 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1.H2 := by
  intro hquad hhigher f hd hb hs
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨T, hT⟩ := eventually_atTop.mp (decreasing f hb.2.2)
  obtain ⟨a, ha, hsmall⟩ := good_shift f hs f.natDegree (max N T)
  let g := taylor (a : ℤ) f
  have hdeg : g.natDegree = f.natDegree := natDegree_taylor _ _
  have hirr : Irreducible g := (MulEquiv.irreducible_iff (taylorEquiv (a : ℤ))).mpr hb.2.1
  have hlc : 0 < g.leadingCoeff := by simpa only [g, leadingCoeff_taylor] using hb.2.2
  have hdec (i : ℕ) (hi : i < g.natDegree) : g.coeff (i+1) < g.coeff i :=
    hT a ((le_max_right N T).trans ha.le) ⟨i, hdeg ▸ hi⟩
  have hgood (p : ℕ) (hp : p.Prime) (hpD : p ≤ g.natDegree) : ¬ (p : ℤ) ∣ g.coeff 0 := by
    simpa only [g, taylor_coeff_zero] using hsmall p hp (hdeg ▸ hpD)
  have hit : ∃ k : ℕ, (g.eval (k : ℤ)).natAbs.Prime := by
    by_cases htwo : g.natDegree = 2
    · apply hquad g htwo hirr
      · simpa only [leadingCoeff, htwo] using hlc
      · exact hdec 1 (by omega)
      · exact hdec 0 (by omega)
      · exact hgood 2 (by decide) (by omega)
    · exact hhigher g (by omega) hirr hlc hdec hgood
  obtain ⟨k, hk⟩ := hit
  refine ⟨k+a, ?_, by omega⟩
  change (f.eval ((k+a : ℕ) : ℤ)).natAbs.Prime
  simpa only [g, taylor_eval, Nat.cast_add] using hk

/-- For an irreducible nonconstant polynomial, avoiding the small primes at
zero is already a certificate that the singleton satisfies the local condition. -/
theorem admissible_of_constant (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ f.natDegree → ¬ (p : ℤ) ∣ f.coeff 0) :
    SchinzelCondition {f} := by
  classical
  intro p hp
  by_cases hpd : p ≤ f.natDegree
  · refine ⟨0, ?_⟩
    intro g hg
    obtain rfl := Finset.mem_singleton.mp hg
    simpa only [Nat.cast_zero, coeff_zero_eq_eval_zero] using hsmall p hp hpd
  · let _ : Fact p.Prime := ⟨hp⟩
    let g := f.map (Int.castRingHom (ZMod p))
    have hg : g ≠ 0 := by
      intro hz
      have hcoeff (i : ℕ) : (p : ℤ) ∣ f.coeff i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        have h := congrArg (fun u : (ZMod p)[X] => u.coeff i) hz
        simpa [g, coeff_map] using h
      have hunit := (isPrimitive_iff_isUnit_of_C_dvd.mp (hi.isPrimitive hd))
        (p : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hcoeff)
      exact hp.ne_one (by simpa using (Int.isUnit_iff_natAbs_eq.mp hunit))
    have hdeg : g.natDegree < p := lt_of_le_of_lt natDegree_map_le (by omega : f.natDegree < p)
    obtain ⟨r, hr⟩ := g.exists_eval_ne_zero_of_natDegree_lt_card hg
      (by simpa only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt] using hdeg)
    refine ⟨r.val, ?_⟩
    intro u hu hdiv
    have hue : u = f := Finset.mem_singleton.mp hu
    subst u
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    have he := eval_natCast_map (Int.castRingHom (ZMod p)) f r.val
    apply hr
    rw [← ZMod.natCast_zmod_val r]
    exact he.trans hz

/-- The two one-hit assertions also follow from the original conjecture. -/
theorem one_hits_of_parent (parent : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1.H2) : H1 ∧ H2 := by
  have one (g : ℤ[X]) (hd : 2 ≤ g.natDegree) (hi : Irreducible g) (hl : 0 < g.leadingCoeff)
      (hs : ∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) :
      ∃ n : ℕ, (g.eval (n : ℤ)).natAbs.Prime := by
    have hdeg : 1 ≤ g.degree := by
      rw [degree_eq_natDegree hi.ne_zero]
      exact_mod_cast (by omega : 1 ≤ g.natDegree)
    have inf := parent g hd ⟨hdeg, hi, hl⟩ (admissible_of_constant g (by omega) hi hs)
    exact (Set.infinite_coe_iff.mp inf).nonempty
  constructor
  · intro g hdeg hi hlead _ _ hodd
    apply one g (by omega) hi (by simpa only [leadingCoeff, hdeg] using hlead)
    intro p hp hl
    have := hp.two_le
    have : p = 2 := by omega
    simpa [this] using hodd
  · intro g hdeg hi hlead _ hsmall
    exact one g (by omega) hi hlead hsmall

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2
