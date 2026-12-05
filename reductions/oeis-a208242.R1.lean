import OMAStatements.S_oeis_a208242

/-! Separate all lengths divisible by three by a restriction on the possible powers. -/

namespace OMA.R_oeis_a208242_R1

open OMA.S_oeis_a208242

def H1 : Prop :=
  ∀ b m y e : ℕ, 1<b → 0 < m → e.Prime → repunit b (3*m)=y^e →
    Odd m ∧ (e=2 ∨ e=3)

def H2 : Prop :=
  ∀ b m y : ℕ, 1<b → Odd m → 1<y → repunit b (3*m)=y^2 →
    y^2 ∈ ({121,343,400} : Finset ℕ)

def H3 : Prop :=
  ∀ b m y : ℕ, 1<b → Odd m → 1<y → repunit b (3*m)=y^3 →
    y^3 ∈ ({121,343,400} : Finset ℕ)

def H4 : Prop :=
  ∀ b m y q : ℕ, 1<b → 2 < m → ¬3∣m → 1<y → 1<q → repunit b m=y^q →
    y^q ∈ ({121,343,400} : Finset ℕ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a208242.main := by
  intro restrict squares cubes other b m y q base len yp qp eq
  by_cases div : 3∣m
  · obtain ⟨t,rfl⟩:=div
    obtain ⟨e,prime,j,hj⟩:=Nat.exists_prime_and_dvd (by omega : q≠1)
    have pos : 0<j := by by_contra! h; interval_cases j; simp_all
    have z : 1<y^j := Nat.one_lt_pow pos.ne' yp
    have power : (y^j)^e=y^q := by rw [←pow_mul,mul_comm j e,←hj]
    have row := eq.trans power.symm
    obtain ⟨odd,two|three⟩:=restrict b t _ e base (by omega) prime row
    · subst e; rw [←power]; exact squares b t _ base odd z row
    · subst e; rw [←power]; exact cubes b t _ base odd z row
  · exact other b m y q base len div yp qp eq

end OMA.R_oeis_a208242_R1
