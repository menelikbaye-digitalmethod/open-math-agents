import OMAStatements.S_oeis_a340462
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-! A triangular primitive hypotenuse must have index 1 modulo 24.
Triangularity of the odd leg also forces the smaller Euclidean parameter
to be a multiple of three. The two remaining systems are square tests. -/

namespace OMA.R_oeis_a340462_R1
open OMA.S_oeis_a340462

def H1 : Prop := ∀ t : ℕ, ∀ m n : ℤ, 0<n → n<m → Int.gcd m n=1 →
  2 ∣ m → 3 ∣ n → n % 2 = 1 →
  m^2+n^2 = (24*(t:ℤ)+1)*(12*t+1) →
  IsSquare (16*m*n+1) → ¬ IsSquare (8*(m^2-n^2)+1)

def H2 : Prop := ∀ t : ℕ, ∀ m n : ℤ, 0<n → n<m → Int.gcd m n=1 →
  m % 2 = 1 → 6 ∣ n →
  m^2+n^2 = (24*(t:ℤ)+1)*(12*t+1) →
  IsSquare (8*(m^2-n^2)+1) → ¬ IsSquare (16*m*n+1)

lemma divisor_mod_four {a b c : ℕ} (h : c^2=a^2+b^2) (hc : a.Coprime b) :
    ∀ d : ℕ, d ∣ c → d%4=1 := by
  have root := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime h hc
  have hodd : ¬ 2 ∣ c := by
    intro he
    have h4 : 4 ∣ c^2 := by simpa [sq] using mul_dvd_mul he he
    obtain ⟨r,hr⟩ := ZMod.isSquare_neg_one_of_dvd h4 root
    exact (show ∀ x : ZMod 4, (-1 : ZMod 4) ≠ x*x by decide) r hr
  intro d hd
  have odd : ¬ 2 ∣ d := fun hh => hodd (dvd_trans hh hd)
  have hd2 := dvd_trans hd (dvd_pow_self c (by decide : 2 ≠ 0))
  obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd hd2 root)
  have sqmod (v : ℕ) : v^2%4=0 ∨ v^2%4=1 := by
    rw [Nat.pow_mod]
    have table : ∀ w : Fin 4, w.val^2%4=0 ∨ w.val^2%4=1 := by decide
    exact table ⟨v%4,Nat.mod_lt _ (by decide)⟩
  have eq : d%4=(x^2%4+y^2%4)%4 := by rw [he,Nat.add_mod]
  have := sqmod x
  have := sqmod y
  omega

lemma hypotenuse_index {c : ℕ} (hd : ∀ d : ℕ, d ∣ c → d%4=1)
    (hc : IsTriangular c) : ∃ t : ℕ, c=(24*t+1)*(12*t+1) := by
  obtain ⟨i,hi⟩ := hc
  have hmul : c*2=i*(i+1) := hi ▸ Nat.div_mul_cancel (Nat.two_dvd_mul_add_one i)
  let u := i/2
  have split : i=2*u ∨ i=2*u+1 := by dsimp [u]; omega
  rcases split with he|he
  · have eq : c=u*(2*u+1) := by rw [he] at hmul; nlinarith
    have h₁ := hd u (eq ▸ dvd_mul_right ..)
    have h₂ := hd (2*u+1) (eq ▸ dvd_mul_left ..)
    omega
  · have eq : c=(2*u+1)*(u+1) := by rw [he] at hmul; nlinarith
    have h₁ : 2*u+1 ∣ c := eq ▸ dvd_mul_right ..
    have h₂ : u+1 ∣ c := eq ▸ dvd_mul_left ..
    have h₃ : ¬ 3 ∣ c := by intro h; have := hd 3 h; omega
    have h₄ := hd (u+1) h₂
    have h₅ : ¬ 3 ∣ 2*u+1 := fun h => h₃ (dvd_trans h h₁)
    have h₆ : ¬ 3 ∣ u+1 := fun h => h₃ (dvd_trans h h₂)
    have d3 : 3 ∣ u := by
      by_contra h
      by_cases h1 : u%3=1
      · exact h₅ ⟨2*(u/3)+1,by omega⟩
      · exact h₆ ⟨u/3+1,by omega⟩
    have d4 : 4 ∣ u := ⟨(u+1)/4,by omega⟩
    have d12 : 12 ∣ u := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd d3 d4
    have hu := (Nat.mul_div_cancel' d12).symm
    refine ⟨u/12, ?_⟩
    calc c = (2*u+1)*(u+1) := eq
         _ = (2*(12*(u/12))+1)*(12*(u/12)+1) := congrArg (fun v => (2*v+1)*(v+1)) hu
         _ = _ := by ring

lemma triangular_square {a : ℕ} (ha : IsTriangular a) : IsSquare (8*(a:ℤ)+1) := by
  obtain ⟨i,hi⟩ := ha
  have h : a*2=i*(i+1) := hi ▸ Nat.div_mul_cancel (Nat.two_dvd_mul_add_one i)
  zify at h
  exact ⟨2*(i:ℤ)+1,by nlinarith⟩

lemma euclid_cases (h₁ : H1) (h₂ : H2) {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (pt : PythagoreanTriple a b c)
    (cop : Nat.Coprime a b) (odd : (a:ℤ)%2=1)
    (ta : IsTriangular a) (tb : IsTriangular b) (tc : IsTriangular c) : False := by
  have cp : Int.gcd (a:ℤ) b = 1 := cop
  obtain ⟨m,n,hA,hB,hC,hmn,par,hm⟩ := pt.coprime_classification' cp odd (by exact_mod_cast hc)
  have heq : c^2=a^2+b^2 := by exact_mod_cast (show (c:ℤ)^2=(a:ℤ)^2+(b:ℤ)^2 by
    simpa [sq] using pt.eq.symm)
  obtain ⟨t,ht⟩ := hypotenuse_index (divisor_mod_four heq cop) tc
  have hct : (c:ℤ)=(24*(t:ℤ)+1)*(12*t+1) := by exact_mod_cast ht
  have form := hC.symm.trans hct
  have pos : 0<n := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by omega) h
    have : (0:ℤ)<b := by exact_mod_cast hb
    omega
  have less : n<m := by
    have : (0:ℤ)<a := by exact_mod_cast ha
    by_contra! ge
    nlinarith [mul_nonneg (sub_nonneg.mpr ge) (show 0 ≤ n+m by omega)]
  have sa := triangular_square ta
  rw [hA] at sa
  have sb : IsSquare (16*m*n+1) := by
    convert triangular_square tb using 1
    rw [hB]
    ring
  obtain ⟨r,hr⟩ := sa
  have three : (3:ℤ) ∣ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp
    have hf := congrArg (fun x : ℤ => (x : ZMod 3)) form
    have hs := congrArg (fun x : ℤ => (x : ZMod 3)) hr
    push_cast at hf hs
    have test : ∀ i j l : ZMod 3, i^2+j^2=1 →
      8*(i^2-j^2)+1=l*l → j=0 := by decide
    rw [show (24:ZMod 3)=0 by decide, show (12:ZMod 3)=0 by decide] at hf
    exact test m n r (by simpa using hf) hs
  rcases par with ⟨hm0,hn1⟩ | ⟨hm1,hn0⟩
  · exact h₁ t m n pos less hmn (by omega) three hn1 form sb ⟨r,hr⟩
  · exact h₂ t m n pos less hmn hm1 (by omega) form ⟨r,hr⟩ sb

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340462.main := by
  rintro h₁ h₂ ⟨a,b,c,ha,hb,hc,pt,cop,ta,tb,tc⟩
  rcases pt.even_odd_of_coprime (show Int.gcd (a:ℤ) b=1 from cop) with h|h
  · exact euclid_cases h₁ h₂ hb ha hc pt.symm cop.symm h.2 tb ta tc
  · exact euclid_cases h₁ h₂ ha hb hc pt cop h.1 ta tb tc

end OMA.R_oeis_a340462_R1
