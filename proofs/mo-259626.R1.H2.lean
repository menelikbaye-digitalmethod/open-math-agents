import OMAReductions.R_mo_259626_R1
/-! Explicit, arbitrarily long positive gaps for 1+x²+y² by independent
prime-square obstructions. Credit: @RGerhardt-Pressmind. -/
open Finset
namespace PolynomialValueGaps

theorem excluded {p n : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (h : n ≡ p [MOD p^2]) : ¬ ∃ x y : ℕ, n = x^2+y^2 := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hp2 : p < p^2 := by nlinarith
  have hd : p ∣ n := (h.dvd_iff (by simp [pow_succ])).mpr dvd_rfl
  have hn2 : ¬p^2 ∣ n := fun hh =>
    (not_le_of_gt hp2) (Nat.le_of_dvd hp0 ((h.dvd_iff dvd_rfl).mp hh))
  have hn : n ≠ 0 := by intro h0; exact hn2 (h0 ▸ dvd_zero _)
  have hc : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  have hfirst : 1 ≤ padicValNat p n := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hd)
  have hsecond : ¬2 ≤ padicValNat p n := fun h₂ => hn2 ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mpr h₂)
  intro hxy
  obtain ⟨t,ht⟩ := Nat.eq_sq_add_sq_iff.mp hxy p hc hp4
  omega

theorem gaps : OMA.S_mo_259626.ValueGaps := by
  classical
  intro L B
  choose next hnext using (fun n : ℕ => Nat.forall_exists_prime_gt_and_modEq n
    (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4))
  let p (i : ℕ) := Nat.rec (motive := fun _ => ℕ) (next (B+L)) (fun _ z => next z) i
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun i => (hnext (p i)).1
  have hpr (i : ℕ) : (p i).Prime ∧ p i ≡ 3 [MOD 4] := by
    cases i with
    | zero => exact (hnext (B+L)).2
    | succ i => exact (hnext (p i)).2
  let moduli (i : Fin L) := (p i)^2
  let residues (i : Fin L) := p i - (B+i.val)
  have compat : Set.Pairwise (univ : Finset (Fin L)) (Function.onFun Nat.Coprime moduli) := by
    intro i _ j _ hij
    exact (((Nat.coprime_primes (hpr i).1 (hpr j).1).mpr
      (fun he => hij (Fin.ext (hmono.injective he)))).pow_left 2).pow_right 2
  obtain ⟨c,hc⟩ := Nat.chineseRemainderOfFinset residues moduli univ
    (fun i _ => pow_ne_zero _ (hpr i).1.ne_zero) compat
  refine ⟨B+c,by omega,?_⟩
  intro i x y hxy
  have hlow : B+i.val ≤ p i := by
    have := (hnext (B+L)).1
    have h' : p 0 ≤ p i := hmono.monotone (Nat.zero_le _)
    change next (B+L) ≤ p i at h'
    omega
  have he : B+c+i.val ≡ p i [MOD (p i)^2] := by
    simpa [residues,moduli,Nat.sub_add_cancel hlow,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using (hc i (mem_univ i)).add_right (B+i.val)
  apply excluded (hpr i).1 (hpr i).2 he
  refine ⟨x.natAbs,y.natAbs,?_⟩
  have hz : ((B+c+i.val : ℕ) : ℤ) = (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 := by
    push_cast at *
    simpa [Int.natCast_natAbs,sq_abs] using (show (B : ℤ)+c+i.val=x^2+y^2 by omega)
  exact_mod_cast hz
end PolynomialValueGaps

theorem OMA.solution : OMA.R_mo_259626_R1.H2 := PolynomialValueGaps.gaps
