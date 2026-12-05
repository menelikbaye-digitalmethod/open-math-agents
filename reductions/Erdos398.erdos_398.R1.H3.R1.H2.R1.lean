import OMAReductions.R_Erdos398_erdos_398_R1_H3_R1

-- Reduction Erdos398.erdos_398.R1.H3.R1.H2.R1 of step Erdos398.erdos_398.R1.H3.R1.H2
-- Credit: @git-xuan

open Finset UniqueFactorizationMonoid
namespace OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R1


theorem rad_factorial (n : ℕ) : radical n.factorial ≤ 4^n := by
  have e : n.factorial.primeFactors=(range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors,mem_filter,mem_range]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨by have := hp.dvd_factorial.mp hd; omega,hp⟩
    · rintro ⟨h,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero _⟩
  rw [Nat.radical_eq_prod_primeFactors,e]
  exact primorial_le_four_pow n

theorem dyadic (s : ℕ) : 2^(s*2^(s+2)) ≤ (2^(s+2)).factorial := by
  induction s with
  | zero => decide
  | succ s ih =>
    let u := 2^(s+2)
    have dbl : 2^(s+1+2)=u+u := by
      change 2^((s+2)+1)=_ ; rw [pow_succ]; dsimp [u]; omega
    have h := Nat.factorial_mul_pow_sub_le_factorial (Nat.le_add_right u u)
    rw [Nat.add_sub_cancel] at h
    rw [dbl]
    calc
      _ = 2^(s*u)*u^u := by
        change 2^((s+1)*(u+u)) = 2^(s*u)*(2^(s+2))^u
        rw [←pow_mul,←pow_add]; congr 1 <;> ring
      _ ≤ u.factorial*u^u := Nat.mul_le_mul_right _ ih
      _ ≤ _ := h

private theorem split_power (u v w : ℕ) : 2^(u*(v+w))=2^(u*v)*(2^u)^w := by
  simp only [Nat.mul_add,pow_add,pow_mul]

theorem factorial_growth {n : ℕ} (hn : 2^25≤n) : 2^(23*n)≤n.factorial := by
  let B := 2^25
  have base : 2^(23*B)≤B.factorial := dyadic 23
  have bound := Nat.factorial_mul_pow_sub_le_factorial hn
  have split : B+(n-B)=n := by omega
  calc
    _ = 2^(23*B)*(2^23)^(n-B) :=
      (congrArg (fun x : ℕ => (2:ℕ)^(23*x)) split.symm).trans (split_power 23 B (n-B))
    _ ≤ B.factorial*B^(n-B) := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 2^23≤2^25) (n-B))
    _ ≤ _ := bound

/-- The c < rad(abc)^1.7 consequence of Baker's explicit abc conjecture, in integer powers. -/
def H1 : Prop := ∀ a b : ℕ, 0<a → 0<b → a.Coprime b →
  (a+b)^10 ≤ (radical (a*b*(a+b)))^17

/-- A finite, independently checkable table of quadratic nonresidue witnesses. -/
def H2 : Prop := ∀ n : ℕ, 10000≤n → n<2^25 →
  ∃ p : ℕ, p.Prime ∧ ¬IsSquare (((n.factorial+1 : ℕ) : ZMod p))

theorem no_square (abc : H1) {n y : ℕ} (hn : 2^25≤n) (eq : n.factorial+1=y^2) : False := by
  have yp : 0<y := by
    by_contra! neg
    have e : y=0 := by omega
    simp [e] at eq
  have rad_mul (a b : ℕ) : radical (a*b)≤radical a*radical b :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero radical_ne_zero) (Nat.pos_of_ne_zero radical_ne_zero)) radical_mul_dvd
  have app := abc n.factorial 1 (Nat.factorial_pos _) (by decide) (by simp)
  rw [eq,mul_one] at app
  have lim : radical (n.factorial*y^2) ≤ 4^n*y := by
    calc
      _ ≤ radical n.factorial*radical (y^2) := rad_mul _ _
      _ ≤ _ := by rw [radical_pow _ (by decide : 2≠0)]; gcongr; exact rad_factorial n; exact Nat.le_of_dvd yp radical_dvd_self
  have cmp : y^3*y^17 ≤ (4^n)^17*y^17 := by
    calc
      _ = (y^2)^10 := by ring
      _ ≤ radical (n.factorial*y^2)^17 := app
      _ ≤ (4^n*y)^17 := by gcongr
      _ = _ := by ring
  have short := Nat.le_of_mul_le_mul_right cmp (by positivity)
  have bad : 2^(69*n) ≤ 2^(68*n) := by
    calc
      _ = (2^(23*n))^3 := by rw [←pow_mul]; congr 1 <;> ring
      _ ≤ n.factorial^3 := by gcongr; exact factorial_growth hn
      _ ≤ (y^3)^2 := by rw [show (y^3)^2=(y^2)^3 by ring,←eq]; gcongr; omega
      _ ≤ ((4^n)^17)^2 := by gcongr
      _ = 2^(68*n) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul]; congr 1 <;> ring
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bad
  omega

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1_H3_R1.H2 := by
  intro abc finite n hn x h
  have div : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have rev := Nat.div_mul_cancel div
  rw [h] at rev
  let y := 2*x+1
  have eq : n.factorial+1=y^2 := by dsimp [y]; nlinarith only [rev]
  by_cases large : 2^25≤n
  · exact no_square abc large eq
  · obtain ⟨p,_,non⟩ := finite n hn (by omega)
    apply non
    refine ⟨(y:ZMod p),?_⟩
    rw [eq,Nat.cast_pow,pow_two]
end OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R1
