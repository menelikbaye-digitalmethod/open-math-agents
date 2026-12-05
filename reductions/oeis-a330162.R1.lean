import OMAStatements.S_oeis_a330162

namespace OMA.R_oeis_a330162_R1
open OMA.S_oeis_a330162

/-- A positive upper cubic inequality forces the infimum to be attained, even
without invoking any global theorem about splitting primes. -/
private lemma witness (d : ℕ) :
    d ∈ S ↔ IsFundNeg d ∧ ∃ p ∈ Finset.Icc 2 (d.sqrt/2),
      p.Prime ∧ Splits (-(d:ℤ)) p ∧ (∀ q ∈ Finset.range p, q.Prime → ¬ Splits (-(d:ℤ)) q) ∧
      4*p^2 < d ∧ d < 4*p^3 := by
  let primes : Set ℕ := {q | q.Prime ∧ Splits (-(d:ℤ)) q}
  constructor
  · rintro ⟨fund,lo,hi⟩
    have pos : 0 < b d := by
      by_contra! h
      have zero : b d = 0 := by omega
      simp [zero] at hi
    have mem : b d ∈ primes := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (s := primes) pos)
    have good : (b d).Prime ∧ Splits (-(d:ℤ)) (b d) := mem
    have bound : 2*b d ≤ d.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    refine ⟨fund,b d,Finset.mem_Icc.mpr ⟨good.1.two_le,by omega⟩,good.1,good.2,?_,lo,hi⟩
    intro q hq prime split
    exact (Nat.notMem_of_lt_sInf (s := primes) (Finset.mem_range.mp hq)) ⟨prime,split⟩
  · rintro ⟨fund,p,_,hp,hs,minimal,lo,hi⟩
    have mem : p ∈ primes := ⟨hp,hs⟩
    have le : b d ≤ p := Nat.sInf_le mem
    have first : b d ∈ primes := Nat.sInf_mem ⟨p,mem⟩
    have eq : b d = p := by
      by_contra h
      exact minimal (b d) (Finset.mem_range.mpr (by omega)) first.1 first.2
    exact ⟨fund,eq ▸ lo,eq ▸ hi⟩

/-- For d congruent to 7 modulo 8 the prime 2 splits, so the upper cubic
inequality bounds d strictly below 32. -/
private lemma small (d : ℕ) (h : d ∈ S) (residue : d%8 = 7) : d < 32 := by
  have split : Splits (-(d:ℤ)) 2 := by
    simp only [Splits,if_true]
    omega
  have le : b d ≤ 2 := Nat.sInf_le (s := {p : ℕ | p.Prime ∧ Splits (-(d:ℤ)) p}) ⟨Nat.prime_two,split⟩
  have hi := h.2.2
  interval_cases e : b d <;> simp_all <;> omega

/-- The finite count only tests splitting at primes no larger than half the square root. -/
def H1 : Prop := by
  classical
  exact (let terms := (Finset.range 1154009).filter fun d => IsFundNeg d ∧
      ∃ p ∈ Finset.Icc 2 (d.sqrt/2), p.Prime ∧ Splits (-(d:ℤ)) p ∧
      (∀ q ∈ Finset.range p, q.Prime → ¬ Splits (-(d:ℤ)) q) ∧ 4*p^2 < d ∧ d < 4*p^3
    terms.card = 810 ∧ 1154008 ∈ terms)

/-- Above the endpoint, each splitting prime in the square/cube window has a
smaller splitting prime. The entire class 7 modulo 8 is already settled. -/
def H2 : Prop := ∀ d : ℕ, 1154008 < d → d%8 ≠ 7 → IsFundNeg d →
    ∀ p ∈ Finset.Icc 2 (d.sqrt/2), p.Prime → Splits (-(d:ℤ)) p →
      4*p^2 < d → d < 4*p^3 → ∃ q < p, q.Prime ∧ Splits (-(d:ℤ)) q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330162.main := by
  classical
  intro finiteCheck tail
  let terms := (Finset.range 1154009).filter fun d => IsFundNeg d ∧
      ∃ p ∈ Finset.Icc 2 (d.sqrt/2), p.Prime ∧ Splits (-(d:ℤ)) p ∧
      (∀ q ∈ Finset.range p, q.Prime → ¬ Splits (-(d:ℤ)) q) ∧ 4*p^2 < d ∧ d < 4*p^3
  change terms.card = 810 ∧ 1154008 ∈ terms at finiteCheck
  have eq : S = (terms : Set ℕ) := by
    ext d
    change d ∈ S ↔ d ∈ (Finset.range 1154009).filter _
    rw [Finset.mem_filter,Finset.mem_range,← witness]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    by_contra! above
    have residue : d%8 ≠ 7 := fun r => by have := small d h r; omega
    obtain ⟨fund,p,bnd,hp,hs,minimal,lo,hi⟩ := (witness d).mp h
    obtain ⟨q,hq,hprime,split⟩ := tail d (by omega) residue fund p bnd hp hs lo hi
    exact minimal q (Finset.mem_range.mpr hq) hprime split
  rw [eq]
  refine ⟨by simpa using finiteCheck.1,finiteCheck.2,?_⟩
  intro d hd
  have := Finset.mem_range.mp (Finset.mem_filter.mp (show d ∈ terms from hd)).1
  omega

end OMA.R_oeis_a330162_R1
