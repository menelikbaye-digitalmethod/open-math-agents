import OMAStatements.S_oeis_a168545

namespace OMA.R_oeis_a168545_R1

/-- The four square roots of 29 modulo 100 reduce to two residues modulo 50. -/
theorem parameters (m : ℕ) : IsSquare (100*m+29) ↔
    ∃ k b : ℕ, b ≤ 1 ∧ m=25*k^2+(23+4*b)*k+(5+2*b) := by
  constructor
  · rintro ⟨q,h⟩
    have rem : (q%100)^2%100=29 := by
      rw [← Nat.pow_mod]
      have he : q^2=100*m+29 := by simpa [pow_two] using h.symm
      rw [he]
      omega
    have tab : ∀ r : Fin 100, r.val^2%100=29 → r.val%50=23 ∨ r.val%50=27 := by decide +kernel
    have r := tab ⟨q%100,Nat.mod_lt _ (by decide)⟩ rem
    change ((q%100)%50=23 ∨ (q%100)%50=27) at r
    rw [Nat.mod_mod_of_dvd q (by decide : 50 ∣ 100)] at r
    rcases r with a|a
    · refine ⟨q/50,0,by decide,?_⟩
      have e : q = 50*(q/50)+23 := by omega
      conv at h => rhs; rw [e]
      nlinarith only [h]
    · refine ⟨q/50,1,by decide,?_⟩
      have e : q = 50*(q/50)+27 := by omega
      conv at h => rhs; rw [e]
      nlinarith only [h]
  · rintro ⟨k,b,h,rfl⟩
    interval_cases b
    · exact ⟨50*k+23,by ring⟩
    · exact ⟨50*k+27,by ring⟩

private theorem nonsquare (k b : ℕ) (hb : b≤1) :
    ¬ IsSquare (25*k^2+(23+4*b)*k+(5+2*b)) := by
  rintro ⟨z,h⟩
  have lo : (5*k+2)^2 < 25*k^2+(23+4*b)*k+(5+2*b) := by interval_cases b <;> nlinarith
  have hi : 25*k^2+(23+4*b)*k+(5+2*b) < (5*k+3)^2 := by interval_cases b <;> nlinarith
  by_cases le : z ≤ 5*k+2
  · nlinarith only [h,lo,Nat.pow_le_pow_left le 2]
  · nlinarith only [h,hi,Nat.pow_le_pow_left (by omega : 5*k+3 ≤ z) 2]

/-- Unbounded prime-power values in the two quadratic progressions. -/
def H1 : Prop := ∀ M : ℕ, ∃ k b p e : ℕ, M<k ∧ b≤1 ∧ p.Prime ∧ 0<e ∧
  25*k^2+(23+4*b)*k+(5+2*b)=p^e

/-- The proper odd powers in these progressions have bounded parameters. -/
def H2 : Prop := ∃ B : ℕ, ∀ k b p e : ℕ, b≤1 → p.Prime → Odd e → 3≤e →
  25*k^2+(23+4*b)*k+(5+2*b)=p^e → k≤B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168545.main := by
  intro h1 h2
  obtain ⟨B,bound⟩ := h2
  apply Set.infinite_iff_exists_gt.mpr
  intro M
  obtain ⟨k,b,p,e,large,hb,hp,ep,val⟩ := h1 (max M B)
  by_cases one : e=1
  · subst e
    rw [pow_one] at val
    refine ⟨p,⟨hp,(parameters p).mpr ⟨k,b,hb,val.symm⟩⟩,?_⟩
    have mk : M < k := lt_of_le_of_lt (le_max_left _ _) large
    nlinarith only [val,mk,Nat.zero_le (b*k),Nat.zero_le (k^2),Nat.zero_le b,Nat.zero_le k]
  · rcases Nat.even_or_odd e with he|he
    · obtain ⟨d,hd⟩ := he
      exact False.elim (nonsquare k b hb ⟨p^d,by rw [val,hd,pow_add]⟩)
    · have lim := bound k b p e hb hp he (by obtain ⟨d,hd⟩ := he; omega) val
      omega

end OMA.R_oeis_a168545_R1
