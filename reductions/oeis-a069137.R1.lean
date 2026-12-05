import OMAStatements.S_oeis_a069137
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.R_oeis_a069137_R1
open OMA.S_oeis_a069137

/-- Choose a prime center and a free cube so that a lift of the cubic residue
lands in the required real interval. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → ∃ p v : ℕ, p.Prime ∧ p%6=5 ∧
  4*p^3+v^3 ≤ n ∧ let R := n-(4*p^3+v^3)
  ∀ u : ℕ, u < 6*p → u^3 ≡ R [MOD 6*p] → ∃ k : ℕ, let a := u+6*p*k
    a^3 ≤ R ∧ R ≤ a^3+6*p^3

/-- Starting with a bounded residual, an obstructed candidate can be exchanged
for one with fewer obstructing primes. Centers may change during the descent. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → ∀ p a v m : ℕ,
  n=4*p^3+a^3+v^3+6*p*m → m ≤ p^2 →
  let bad (s : ℕ) := s.primeFactors.filter fun q => q%4=3 ∧ ¬ Even (padicValNat q s)
  (bad m).Nonempty → ∃ P A V M : ℕ, n=4*P^3+A^3+V^3+6*P*M ∧
    M ≤ P^2 ∧ (bad M).card < (bad m).card

lemma cube_mod_six (r : ℕ) : r^3 ≡ r [MOD 6] := by
  change r^3%6=r%6
  rw [Nat.pow_mod]
  have h := Nat.mod_lt r (by decide : 0<6)
  interval_cases r%6 <;> decide

/-- Cubing hits every residue modulo 6p, including nonunits. -/
lemma modular_root {p : ℕ} (hp : p.Prime) (h5 : p%6=5) (r : ℕ) :
    ∃ u : ℕ, u < 6*p ∧ u^3 ≡ r [MOD 6*p] := by
  let e := (2*(p-1)+1)/3
  have pe : e*3=(p-1)*2+1 := by dsimp [e]; omega
  have ep : 0 < e := by omega
  have cop : Nat.Coprime 6 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have le := Nat.le_of_dvd (by decide : 0<6) hd
    have e5 : p=5 := by omega
    subst p; norm_num at hd
  have hpRoot : (r^e)^3 ≡ r [MOD p] := by
    by_cases hd : p ∣ r
    · have z := (hd.modEq_zero_nat.pow e).pow 3
      have rootZero : (r^e)^3 ≡ 0 [MOD p] := by simpa [Nat.zero_pow ep] using z
      exact rootZero.trans hd.zero_modEq_nat
    · have fermat := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hd).symm
      rw [← pow_mul,pe,pow_succ,pow_mul]
      simpa using ((fermat.pow 2).mul_right r)
  let u := Nat.chineseRemainder cop r (r^e)
  refine ⟨u,Nat.chineseRemainder_lt_mul cop _ _ (by decide) hp.ne_zero,?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  exact ⟨(u.property.1.pow 3).trans (cube_mod_six r),(u.property.2.pow 3).trans hpRoot⟩

lemma initial {n p v : ℕ} (hp : p.Prime) (h5 : p%6=5) (hv : 4*p^3+v^3 ≤ n)
    (window : let R := n-(4*p^3+v^3)
      ∀ u : ℕ, u < 6*p → u^3 ≡ R [MOD 6*p] → ∃ k : ℕ, let a := u+6*p*k
        a^3 ≤ R ∧ R ≤ a^3+6*p^3) :
    ∃ a m : ℕ, n=4*p^3+a^3+v^3+6*p*m ∧ m ≤ p^2 := by
  let R := n-(4*p^3+v^3)
  obtain ⟨u,hu,root⟩ := modular_root hp h5 R
  obtain ⟨k,hk⟩ := window u hu root
  let a := u+6*p*k
  change a^3 ≤ R ∧ R ≤ a^3+6*p^3 at hk
  have lift : a ≡ u [MOD 6*p] := by simp [a,Nat.ModEq,Nat.add_mod]
  obtain ⟨m,hm⟩ := ((lift.pow 3).trans root).dvd'
  have e : R=a^3+6*p*m := by omega
  have eqR : R+(4*p^3+v^3)=n := Nat.sub_add_cancel hv
  refine ⟨a,m,by omega,?_⟩
  by_contra! lt
  have h := Nat.mul_lt_mul_of_pos_left lt (show 0<6*p by have := hp.pos; omega)
  nlinarith only [h,hk.2,e]

lemma reconstruct {n p a v m : ℕ} (eq : n=4*p^3+a^3+v^3+6*p*m) (bound : m ≤ p^2)
    (clean : ∀ q ∈ m.primeFactors, q%4=3 → Even (padicValNat q m)) : IsSumOfSixCubes n := by
  obtain ⟨x,y,h⟩ := Nat.eq_sq_add_sq_iff.mpr clean
  have hx : x ≤ p := Nat.mul_self_le_mul_self_iff.mp (by nlinarith)
  have hy : y ≤ p := Nat.mul_self_le_mul_self_iff.mp (by nlinarith)
  refine ⟨a,v,p+x,p-x,p+y,p-y,?_⟩
  rw [eq,h]
  zify [hx,hy]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069137.main := by
  classical
  rintro ⟨B,seed⟩ ⟨C,exchange⟩
  apply (Set.finite_le_nat (max B C)).subset
  intro n hn
  change ¬ IsSumOfSixCubes n at hn
  change n ≤ max B C
  by_contra! large
  obtain ⟨p,v,hp,h5,hv,window⟩ := seed n (lt_of_le_of_lt (le_max_left _ _) large)
  obtain ⟨a,m,eq,bound⟩ := initial hp h5 hv window
  let bad (s : ℕ) := s.primeFactors.filter fun q => q%4=3 ∧ ¬ Even (padicValNat q s)
  let feasible (j : ℕ) := ∃ p a v m : ℕ, n=4*p^3+a^3+v^3+6*p*m ∧
    m ≤ p^2 ∧ (bad m).card=j
  have existsSize : ∃ j, feasible j := ⟨_,p,a,v,m,eq,bound,rfl⟩
  obtain ⟨P,A,V,M,hN,hM,minimal⟩ := Nat.find_spec existsSize
  by_cases obstruction : (bad M).Nonempty
  · obtain ⟨P',A',V',M',hN',hM',less⟩ := exchange n (lt_of_le_of_lt (le_max_right _ _) large)
      P A V M hN hM obstruction
    have smaller : feasible (bad M').card := ⟨P',A',V',M',hN',hM',rfl⟩
    have least := Nat.find_min' existsSize smaller
    change (bad M').card < (bad M).card at less
    omega
  · apply hn (reconstruct hN hM ?_)
    intro q hq h3
    by_contra odd
    exact obstruction ⟨q,Finset.mem_filter.mpr ⟨hq,h3,odd⟩⟩

end OMA.R_oeis_a069137_R1
