import OMAReductions.R_oeis_a397790_R1

/-! The two midpoints differ on the integer window m² < N < m²+h²,
where a=m-h and b=m+h. Gaps of two or four cannot contribute a prime
cube for consecutive prime endpoints. On larger gaps separate the
square-root remainder at m from the possibility of crossing another square.
Source: https://oeis.org/A397790 -/
namespace OMA.R_oeis_a397790_R1_H1_R1

/-- The midpoint is the integer square root. Test the actual remainder. -/
def H1 : Prop :=
  ∀ m h q : ℕ, 3 ≤ h → h < m → (m-h).Prime → (m+h).Prime → q.Prime →
    (∀ p : ℕ, p.Prime → p ≤ m-h ∨ m+h ≤ p) → Nat.sqrt (q^3) = m →
    0 < q^3-m^2 → h^2 ≤ q^3-m^2

/-- A window that reaches the next square must pay the full square spacing. -/
def H2 : Prop :=
  ∀ m h q : ℕ, 3 ≤ h → h < m → (m-h).Prime → (m+h).Prime → q.Prime →
    (∀ p : ℕ, p.Prime → p ≤ m-h ∨ m+h ≤ p) → 2*m+1 < h^2 →
    (m+1)^2 ≤ q^3 → m^2+h^2 ≤ q^3

theorem midpoint_window (a h N : ℕ) :
    ((a+(a+2*h))^2 < 4*N ∧ 2*N < a^2+(a+2*h)^2) ↔
    ((a+h)^2 < N ∧ N < (a+h)^2+h^2) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

private theorem cube_mod_nine (q : ℕ) : q^3 % 9 ≠ 2 := by
  rw [Nat.pow_mod]
  have hh := Nat.mod_lt q (by decide : 0 < 9)
  interval_cases q % 9 <;> decide

theorem gap_four (a q : ℕ) (ha : a.Prime) (hb : (a+4).Prime) (hq : q.Prime)
    (adj : ∀ p : ℕ, p.Prime → p ≤ a ∨ a+4 ≤ p) :
    ¬ ((a+2)^2 < q^3 ∧ q^3 < (a+2)^2+4) := by
  intro ⟨hl,hr⟩
  have ha3 : 3 < a := by
    have ha2 := ha.two_le
    by_contra! ht
    interval_cases a
    · norm_num at hb
    · have := adj 5 (by decide); omega
  have nd₁ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp
  have nd₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp
  have h3 : 3 ∣ a+2 := by omega
  obtain ⟨v,hv⟩ := h3
  have h9 : (a+2)^2 % 9 = 0 := by
    rw [hv, mul_pow]; simp
  have ho := ha.eq_two_or_odd'
  have hqo := hq.eq_two_or_odd'
  obtain ⟨i,hi⟩ : Odd a := ho.resolve_left (by omega)
  obtain ⟨j,hj⟩ : Odd q := hqo.resolve_left (by rintro rfl; nlinarith)
  have he : q^3=(a+2)^2+2 := by
    have hp : Odd (q^3) := (show Odd q from ⟨j,hj⟩).pow
    have hm : Odd ((a+2)^2) := (show Odd (a+2) from ⟨i+1,by omega⟩).pow
    rcases hp with ⟨x,hx⟩; rcases hm with ⟨y,hy⟩; omega
  exact cube_mod_nine q (by rw [he, Nat.add_mod, h9])

theorem main : H1 → H2 → OMA.R_oeis_a397790_R1.H1 := by
  intro near far a b q ha hb hq hab adj hbad
  have ha2 := ha.two_le
  have hoa : Odd a := ha.eq_two_or_odd'.resolve_left (by
    rintro rfl
    have := adj 3 (by decide); have : b=3 := by omega
    subst b; norm_num at hbad; omega)
  obtain ⟨i,hi⟩ := hoa
  obtain ⟨j,hj⟩ := hb.eq_two_or_odd'.resolve_left (by omega)
  let h := j-i
  have he : b=a+2*h := by dsimp [h]; omega
  rw [he] at hbad hb adj
  obtain ⟨hl,hr⟩ := (midpoint_window a h (q^3)).mp hbad
  have hlarge : 3 ≤ h := by
    by_contra! ht
    interval_cases h
    · omega
    · nlinarith
    · exact gap_four a q ha hb hq adj ⟨hl,hr⟩
  let m := a+h
  change m^2 < q^3 at hl
  change q^3 < m^2+h^2 at hr
  have hma : m-h=a := by dsimp [m]; omega
  have hmb : m+h=a+2*h := by dsimp [m]; omega
  have hlt : h < m := by dsimp [m]; omega
  have hs := Nat.sqrt_le' (q^3)
  have hs' := Nat.lt_succ_sqrt' (q^3)
  by_cases hh : Nat.sqrt (q^3) = m
  · have := near m h q hlarge hlt (hma ▸ ha) (hmb ▸ hb) hq
      (by simpa only [hma,hmb] using adj) hh (by omega)
    omega
  · have hnext : (m+1)^2 ≤ q^3 := by
      have : m ≤ Nat.sqrt (q^3) := Nat.le_sqrt.mpr (by nlinarith)
      nlinarith [Nat.pow_le_pow_left (show m+1 ≤ Nat.sqrt (q^3) by omega) 2]
    have := far m h q hlarge hlt (hma ▸ ha) (hmb ▸ hb) hq
      (by simpa only [hma,hmb] using adj) (by nlinarith) hnext
    omega

end OMA.R_oeis_a397790_R1_H1_R1
