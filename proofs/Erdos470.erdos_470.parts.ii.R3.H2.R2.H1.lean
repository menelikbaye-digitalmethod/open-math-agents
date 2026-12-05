import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import Mathlib

/-!
# Arithmetic obstruction for the complementary dyadic prime-pair families

Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro).
Apache-2.0. Assembled on 1 December 2026 from the separately verified
arithmetic certificates. Only declarations needed for this child are inlined.

The positive residue certificate and the two natural-number interfaces imply
the exact H1 of the combined parent. This proves neither primality nor the
remaining prime-pair infinitude hypothesis H2.
-/

/- Inlined from restored/weird470-integration/research/weird470-refinements/lean/IannucciBound.lean; SHA-256 3486c7faf057dae81474cef322f755189546469cc1b192d43dd6fb94664931f4. -/
namespace WeirdAbundance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def BlockFree (M p q E : ℤ) : Prop :=
  ¬ ∃ a b c : ℤ, 0 ≤ a ∧ a ≤ M ∧ 0 ≤ b ∧ b ≤ M ∧ 0 ≤ c ∧ c ≤ M ∧
    E = a + b * p + c * q

end WeirdAbundance

/- Inlined from restored/weird470-integration/research/weird470-refinements/lean/Construction.lean; SHA-256 4e39c4436c30a14d472c06595a17f3786aebbe4efd0f8a1fe5e150f8da689e18. -/
namespace WeirdAbundance.Construction

open Finset WeirdAbundance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem residue_certificate (M d p q E h t s e A : ℤ)
    (hp : p = M + d) (hp0 : 0 < p) (hq0 : 0 < q)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (he : 0 < e)
    (hend : e + h * s < d)
    (hq : q = t * p + s) (hE : E + e = A * p)
    (hupper : E < (h + 1) * q) : BlockFree M p q E := by
  rintro ⟨a, b, c, ha0, haM, hb0, _, hc0, _, hrepr⟩
  have hch : c ≤ h := by
    by_contra hn
    have hx := mul_le_mul_of_nonneg_right (show h + 1 ≤ c by omega) hq0.le
    have hy := mul_nonneg hb0 hp0.le
    nlinarith only [hx, hy, hrepr, ha0, hupper]
  have hdiv : p ∣ a + e + c * s := by
    refine ⟨A - b - c * t, ?_⟩
    rw [hq] at hrepr
    nlinarith only [hrepr, hE]
  have hlo : 0 < a + e + c * s := by positivity
  have hhi : a + e + c * s < p := by
    have hx := mul_le_mul_of_nonneg_right hch hs
    nlinarith only [haM, hx, hp, hend]
  obtain ⟨z, hz⟩ := hdiv
  have hzpos : 0 < z := by
    by_contra hn
    have hx := mul_nonpos_of_nonneg_of_nonpos hp0.le (show z ≤ 0 by omega)
    nlinarith only [hz, hlo, hx]
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hp0.le
  nlinarith only [hx, hz, hhi]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positive_parameter_family (M d t r : ℤ)
    (hM : 3 ≤ M) (hr : 1 ≤ r) (hrt : r < t)
    (hMrel : M = t * (d + r) + r + 1)
    (hgap : (t + 1) * r + 1 < d) :
    let p := M + d
    let q := t * p + t + 1
    let E := M * (p + 1) - d * q
    2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E := by
  let p := M + d
  let q := t * p + t + 1
  let E := M * (p + 1) - d * q
  let e := d - (t + 1) * r - 1
  let A := r * (t + 1) + 1
  change 2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E
  have ht : 2 ≤ t := by omega
  have hd : 2 ≤ d := by
    have hx : 0 ≤ (t + 1) * r := by positivity
    omega
  have hdM : d < M := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) (show 0 ≤ d by omega)
    have hy : 0 ≤ t * r := by positivity
    nlinarith only [hMrel, hx, hy, hr]
  have hp0 : 0 < p := by dsimp [p]; omega
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hpq : p < q := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) hp0.le
    dsimp [q]
    nlinarith only [hx, ht]
  have he : 0 < e := by dsimp [e]; omega
  have hEeq : E + e = A * p := by
    dsimp [E, q, p, e, A]
    rw [hMrel]
    ring
  have hend : e + r * (t + 1) < d := by dsimp [e]; nlinarith
  have hupper : E < (r + 1) * q := by
    have hx := mul_nonpos_of_nonpos_of_nonneg (show r + 1 - t ≤ 0 by omega) hp0.le
    have hy : 0 ≤ (r + 1) * (t + 1) := by positivity
    dsimp [A] at hEeq
    dsimp [q]
    nlinarith only [hEeq, he, hx, hy]
  have hEr : E - r * q = (r + 1) * p - d + 1 := by
    dsimp [A, e] at hEeq
    dsimp [q]
    nlinarith only [hEeq]
  have hEq : q ≤ E := by
    have hx : 0 ≤ r * p := by positivity
    have hpD : d < p := by dsimp [p]; omega
    have hy := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hq0.le
    nlinarith only [hEr, hx, hpD, hy]
  refine ⟨hd, hdM, hpq, hEq, ?_⟩
  exact residue_certificate M d p q E r t (t + 1) e A rfl hp0 hq0
    (by omega) (by omega) he hend (by dsimp [q]; ring) hEeq hupper

end WeirdAbundance.Construction

/- Inlined from restored/weird470-integration/research/weird470-refinements/lean/DyadicFamily.lean; SHA-256 72c93f0dbfb64bb4fef03ec6574d32518173abd86f1f000ff6fa516b0ff38da5. -/
namespace WeirdAbundance.DyadicFamily

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def core (x : ℤ) : ℤ := x ^ 3 - 1

end WeirdAbundance.DyadicFamily

/- Inlined from restored/weird470-integration/research/weird470-refinements/lean/DyadicGeneral.lean; SHA-256 a2860d23ed7bbabacfdd0b19363d718e460e11b1d83e491fb3238654a62cfb5e. -/
namespace WeirdAbundance.DyadicGeneral

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def offset (x c : ℤ) : ℤ := x ^ 2 - (c + 1) * x + c ^ 3 + c ^ 2 - c + 1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def first (x c : ℤ) : ℤ := DyadicFamily.core x + offset x c

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def second (x c : ℤ) : ℤ := (x + c) * first x c + (x + c) + 1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def excess (x c : ℤ) : ℤ :=
  DyadicFamily.core x * (first x c + 1) - offset x c * second x c

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_identity (x c : ℤ) :
    DyadicFamily.core x =
      (x + c) * (offset x c + (x + c - c ^ 3 - 2)) + (x + c - c ^ 3 - 2) + 1 := by
  dsimp [DyadicFamily.core, offset]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem residue_identity (x c : ℤ) :
    offset x c - ((x + c) + 1) * (x + c - c ^ 3 - 2) - 1 =
      (c ^ 3 - 3 * c) * x + c ^ 4 + 2 * c ^ 3 + 2 := by
  dsimp [offset]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem x_lower_bound (x c : ℤ) (hc : 3 ≤ c)
    (hx : c ^ 3 - c + 3 ≤ x) : 27 ≤ x := by
  have hc0 : 0 ≤ c - 3 := by omega
  have hpoly : 0 ≤ (c - 3) * (c ^ 2 + 3 * c + 8) := by positivity
  nlinarith only [hpoly, hx]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem residue_gap (x c : ℤ) (hc : 3 ≤ c)
    (hx : c ^ 3 - c + 3 ≤ x) :
    ((x + c) + 1) * (x + c - c ^ 3 - 2) + 1 < offset x c := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) (x_lower_bound x c hc hx)
  have hc0 : 0 ≤ c := by omega
  have hcoef : 0 ≤ c ^ 3 - 3 * c := by
    have hh : 0 ≤ c * (c ^ 2 - 3) :=
      mul_nonneg hc0 (by nlinarith only [hc, sq_nonneg (c - 3)])
    nlinarith only [hh]
  have hpos : 0 < (c ^ 3 - 3 * c) * x + c ^ 4 + 2 * c ^ 3 + 2 := by positivity
  have hi := residue_identity x c
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem admissible (x c : ℤ) (hc : 3 ≤ c) (hx : c ^ 3 - c + 3 ≤ x) :
    2 ≤ offset x c ∧ offset x c < DyadicFamily.core x ∧ first x c < second x c ∧
      second x c ≤ excess x c ∧
        BlockFree (DyadicFamily.core x) (first x c) (second x c) (excess x c) := by
  have hx27 := x_lower_bound x c hc hx
  have hM : 3 ≤ DyadicFamily.core x := by
    have hx0 : 0 ≤ x - 4 := by omega
    have hpoly : 0 ≤ (x - 4) * (x ^ 2 + 4 * x + 16) := by positivity
    dsimp [DyadicFamily.core]
    nlinarith only [hpoly]
  have hr : 1 ≤ x + c - c ^ 3 - 2 := by omega
  have hrt : x + c - c ^ 3 - 2 < x + c := by
    have : 0 ≤ c ^ 3 := by positivity
    omega
  exact positive_parameter_family (DyadicFamily.core x) (offset x c)
    (x + c) (x + c - c ^ 3 - 2) hM hr hrt
    (core_identity x c) (residue_gap x c hc hx)

end WeirdAbundance.DyadicGeneral

/- Inlined from new_research/variable_c/VariableCArithmetic.lean; SHA-256 e27f69629db8c340dc1d749e9cac0eb0e6899112817919f308fcb5e06200118c. -/
namespace WeirdAbundance.VariableCArithmetic

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arithmetic_nat (x c p q : ℕ) (hc : 3 ≤ c)
    (hwindow : c^3+3 ≤ x+c)
    (hpdef : p+(c+1)*x+c = x^3+x^2+c^3+c^2)
    (hqdef : q = (x+c)*(p+1)+1) :
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B)) := by
  have hcZ : (3 : ℤ) ≤ c := by exact_mod_cast hc
  have hxZ : (c : ℤ)^3-c+3 ≤ x := by
    have hh : (c : ℤ)^3+3 ≤ (x : ℤ)+c := by exact_mod_cast hwindow
    linarith only [hh]
  obtain ⟨hd,hdM,orderZ,excessZ,free⟩ :=
    DyadicGeneral.admissible (x : ℤ) (c : ℤ) hcZ hxZ
  have hpZ : (p : ℤ) = DyadicGeneral.first (x : ℤ) c := by
    have hh : (p : ℤ)+((c : ℤ)+1)*x+c =
        (x : ℤ)^3+(x : ℤ)^2+(c : ℤ)^3+(c : ℤ)^2 := by
      exact_mod_cast hpdef
    dsimp [DyadicGeneral.first, DyadicFamily.core, DyadicGeneral.offset]
    nlinarith only [hh]
  have hqZ : (q : ℤ) = DyadicGeneral.second (x : ℤ) c := by
    rw [DyadicGeneral.second, ← hpZ]
    exact_mod_cast hqdef
  rw [← hpZ, ← hqZ] at orderZ free
  rw [← hqZ] at excessZ
  have hpowZ : (1 : ℤ) ≤ (x : ℤ)^3 := by
    dsimp [DyadicFamily.core] at hdM
    linarith only [hd,hdM]
  have hpow : 1 ≤ x^3 := by exact_mod_cast hpowZ
  have hcoreCast : ((x^3-1 : ℕ) : ℤ) = (x : ℤ)^3-1 := by
    have hh : ((x^3-1 : ℕ) : ℤ)+1 = (x : ℤ)^3 := by
      exact_mod_cast Nat.sub_add_cancel hpow
    omega
  have lowerZ : (x : ℤ)^3 < p := by
    dsimp [DyadicGeneral.first, DyadicFamily.core] at hpZ
    linarith only [hpZ,hd]
  have lower : x^3 < p := by exact_mod_cast lowerZ
  have order : p < q := by exact_mod_cast orderZ
  let S : ℕ := (x^3-1)*(p+1)*(q+1)
  let T : ℕ := x^3*p*q
  have identity : DyadicGeneral.excess (x : ℤ) c = (S : ℤ)-(T : ℤ) := by
    have offsetZ : DyadicGeneral.offset (x : ℤ) c =
        (p : ℤ)-((x : ℤ)^3-1) := by
      dsimp [DyadicGeneral.first, DyadicFamily.core] at hpZ
      omega
    dsimp only [DyadicGeneral.excess]
    rw [← hpZ, ← hqZ, offsetZ]
    dsimp only [S,T,DyadicFamily.core]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,hcoreCast]
    ring
  have qpositive : (0 : ℤ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have abundantZ : (T : ℤ) < S := by
    rw [identity] at excessZ
    linarith only [qpositive,excessZ]
  have abundant : T < S := by exact_mod_cast abundantZ
  have excessCast : ((S-T : ℕ) : ℤ) = DyadicGeneral.excess (x : ℤ) c := by
    have hh : ((S-T : ℕ) : ℤ)+(T : ℤ) = (S : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel abundant.le
    linarith only [hh,identity]
  have excess : q ≤ S-T := by
    have hh : (q : ℤ) ≤ ((S-T : ℕ) : ℤ) := by
      rw [excessCast]
      exact excessZ
    exact_mod_cast hh
  change x^3 < p ∧ p < q ∧ T < S ∧ q ≤ S-T ∧ _
  refine ⟨lower,order,abundant,excess,?_⟩
  intro a b ha hb hbad
  let r : ℕ := (S-T)-(a*p+b*q)
  have hradd : r+(a*p+b*q) = S-T := Nat.sub_add_cancel hbad.1
  have hr : r < x^3 := by omega
  have haZ : (a : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (a : ℤ) < (x : ℤ)^3 := by exact_mod_cast ha
    dsimp [DyadicFamily.core]
    omega
  have hbZ : (b : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (b : ℤ) < (x : ℤ)^3 := by exact_mod_cast hb
    dsimp [DyadicFamily.core]
    omega
  have hrZ : (r : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (r : ℤ) < (x : ℤ)^3 := by exact_mod_cast hr
    dsimp [DyadicFamily.core]
    omega
  apply free
  refine ⟨(r : ℤ),(a : ℤ),(b : ℤ),by positivity,hrZ,
    by positivity,haZ,by positivity,hbZ,?_⟩
  have hh : (r : ℤ)+((a : ℤ)*p+(b : ℤ)*q) = ((S-T : ℕ) : ℤ) := by
    exact_mod_cast hradd
  rw [excessCast] at hh
  linarith only [hh]

end WeirdAbundance.VariableCArithmetic

/- Inlined from new_research/below_cube/BelowCube.lean; SHA-256 282083306809039c03f2883ab43d3413447ddf8dc75fca4f8939aa22fc8df389. -/
namespace WeirdAbundance.BelowCube

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def offset (x c : ℤ) : ℤ := x^2+c*x+c^2-c^3+2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def first (x c : ℤ) : ℤ := DyadicFamily.core x+offset x c

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def second (x c : ℤ) : ℤ := (x-c)*first x c+(x-c)+1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def excess (x c : ℤ) : ℤ :=
  DyadicFamily.core x*(first x c+1)-offset x c*second x c

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_identity (x c : ℤ) :
    DyadicFamily.core x = (x-c)*(offset x c+(c^3-2))+(c^3-2)+1 := by
  dsimp [DyadicFamily.core,offset]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem cube_bound (c : ℤ) (hc : 2 ≤ c) : 8 ≤ c^3 := by
  have hc0 : 0 ≤ c := by omega
  have hc2 : 0 ≤ c-2 := by omega
  have h : 0 ≤ (c-2)*(c^2+2*c+4) := by positivity
  nlinarith only [h]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem x_bound (x c : ℤ) (hc : 2 ≤ c)
    (hx : c^3+c-1 ≤ x) : 9 ≤ x := by
  have h := cube_bound c hc
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem residue_gap (x c : ℤ) (hc : 2 ≤ c) (hx : c^3+c-1 ≤ x) :
    ((x-c)+1)*(c^3-2)+1 < offset x c := by
  have hx9 := x_bound x c hc hx
  have hx0 : 0 ≤ x := by omega
  have hc0 : 0 ≤ c := by omega
  have hc2 : 0 ≤ c-2 := by omega
  have hd : 0 ≤ x-c^3-c+1 := by omega
  have pos : 0 < x*(x-c^3-c+1)+(2*c+1)*x+
      (c-2)^4+6*(c-2)^3+13*(c-2)^2+10*(c-2)+3 := by positivity
  have identity : offset x c-((x-c)+1)*(c^3-2)-1 =
      x*(x-c^3-c+1)+(2*c+1)*x+
        (c-2)^4+6*(c-2)^3+13*(c-2)^2+10*(c-2)+3 := by
    dsimp [offset]
    ring
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem admissible (x c : ℤ) (hc : 2 ≤ c) (hx : c^3+c-1 ≤ x) :
    2 ≤ offset x c ∧ offset x c < DyadicFamily.core x ∧ first x c < second x c ∧
      second x c ≤ excess x c ∧
        BlockFree (DyadicFamily.core x) (first x c) (second x c) (excess x c) := by
  have hx9 := x_bound x c hc hx
  have hx0 : 0 ≤ x := by omega
  have hx2 : 0 ≤ x-2 := by omega
  have hM : 3 ≤ DyadicFamily.core x := by
    have h : 0 ≤ (x-2)*(x^2+2*x+4) := by positivity
    dsimp [DyadicFamily.core]
    nlinarith only [h]
  have hr : 1 ≤ c^3-2 := by have := cube_bound c hc; omega
  have hrt : c^3-2 < x-c := by omega
  exact positive_parameter_family (DyadicFamily.core x) (offset x c) (x-c) (c^3-2)
    hM hr hrt (core_identity x c) (residue_gap x c hc hx)

end WeirdAbundance.BelowCube

/- Inlined from new_research/combined-reduction/BelowCubeArithmetic.lean; SHA-256 8837d2ec8a3598c1b3e04d1a288cf0eb6c7a0b5f8a210cf6864150a79e5103ae. -/
namespace WeirdAbundance.BelowCubeArithmetic

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arithmetic_nat (x c p q : ℕ) (hc : 2 ≤ c)
    (hwindow : c^3+c ≤ x+1)
    (hpdef : p+c^3 = x^3+x^2+c*x+c^2+1)
    (hqdef : q = (x-c)*(p+1)+1) :
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B)) := by
  have hcZ : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hxZ : (c : ℤ)^3+c-1 ≤ x := by
    have hh : (c : ℤ)^3+c ≤ (x : ℤ)+1 := by exact_mod_cast hwindow
    linarith only [hh]
  have hcubepositive : 0 < c^3 := pow_pos (by omega) _
  have hcx : c ≤ x := by omega
  have subCast : ((x-c : ℕ) : ℤ) = (x : ℤ)-c := by
    have hh : ((x-c : ℕ) : ℤ)+(c : ℤ) = x := by
      exact_mod_cast Nat.sub_add_cancel hcx
    omega
  obtain ⟨hd,hdM,orderZ,excessZ,free⟩ :=
    BelowCube.admissible (x : ℤ) (c : ℤ) hcZ hxZ
  have hpZ : (p : ℤ) = BelowCube.first (x : ℤ) c := by
    have hh : (p : ℤ)+(c : ℤ)^3 =
        (x : ℤ)^3+(x : ℤ)^2+(c : ℤ)*x+(c : ℤ)^2+1 := by
      exact_mod_cast hpdef
    dsimp [BelowCube.first, DyadicFamily.core, BelowCube.offset]
    nlinarith only [hh]
  have hqZ : (q : ℤ) = BelowCube.second (x : ℤ) c := by
    have hh : (q : ℤ) = ((x-c : ℕ) : ℤ)*((p : ℤ)+1)+1 := by
      exact_mod_cast hqdef
    rw [subCast] at hh
    rw [BelowCube.second, ← hpZ]
    nlinarith only [hh]
  rw [← hpZ, ← hqZ] at orderZ free
  rw [← hqZ] at excessZ
  have hpowZ : (1 : ℤ) ≤ (x : ℤ)^3 := by
    dsimp [DyadicFamily.core] at hdM
    linarith only [hd,hdM]
  have hpow : 1 ≤ x^3 := by exact_mod_cast hpowZ
  have hcoreCast : ((x^3-1 : ℕ) : ℤ) = (x : ℤ)^3-1 := by
    have hh : ((x^3-1 : ℕ) : ℤ)+1 = (x : ℤ)^3 := by
      exact_mod_cast Nat.sub_add_cancel hpow
    omega
  have lowerZ : (x : ℤ)^3 < p := by
    dsimp [BelowCube.first, DyadicFamily.core] at hpZ
    linarith only [hpZ,hd]
  have lower : x^3 < p := by exact_mod_cast lowerZ
  have order : p < q := by exact_mod_cast orderZ
  let S : ℕ := (x^3-1)*(p+1)*(q+1)
  let T : ℕ := x^3*p*q
  have identity : BelowCube.excess (x : ℤ) c = (S : ℤ)-(T : ℤ) := by
    have offsetZ : BelowCube.offset (x : ℤ) c =
        (p : ℤ)-((x : ℤ)^3-1) := by
      dsimp [BelowCube.first, DyadicFamily.core] at hpZ
      omega
    dsimp only [BelowCube.excess]
    rw [← hpZ, ← hqZ, offsetZ]
    dsimp only [S,T,DyadicFamily.core]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,hcoreCast]
    ring
  have qpositive : (0 : ℤ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have abundantZ : (T : ℤ) < S := by
    rw [identity] at excessZ
    linarith only [qpositive,excessZ]
  have abundant : T < S := by exact_mod_cast abundantZ
  have excessCast : ((S-T : ℕ) : ℤ) = BelowCube.excess (x : ℤ) c := by
    have hh : ((S-T : ℕ) : ℤ)+(T : ℤ) = (S : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel abundant.le
    linarith only [hh,identity]
  have excess : q ≤ S-T := by
    have hh : (q : ℤ) ≤ ((S-T : ℕ) : ℤ) := by
      rw [excessCast]
      exact excessZ
    exact_mod_cast hh
  change x^3 < p ∧ p < q ∧ T < S ∧ q ≤ S-T ∧ _
  refine ⟨lower,order,abundant,excess,?_⟩
  intro a b ha hb hbad
  let r : ℕ := (S-T)-(a*p+b*q)
  have hradd : r+(a*p+b*q) = S-T := Nat.sub_add_cancel hbad.1
  have hr : r < x^3 := by omega
  have haZ : (a : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (a : ℤ) < (x : ℤ)^3 := by exact_mod_cast ha
    dsimp [DyadicFamily.core]
    omega
  have hbZ : (b : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (b : ℤ) < (x : ℤ)^3 := by exact_mod_cast hb
    dsimp [DyadicFamily.core]
    omega
  have hrZ : (r : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (r : ℤ) < (x : ℤ)^3 := by exact_mod_cast hr
    dsimp [DyadicFamily.core]
    omega
  apply free
  refine ⟨(r : ℤ),(a : ℤ),(b : ℤ),by positivity,hrZ,
    by positivity,haZ,by positivity,hbZ,?_⟩
  have hh : (r : ℤ)+((a : ℤ)*p+(b : ℤ)*q) = ((S-T : ℕ) : ℤ) := by
    exact_mod_cast hradd
  rw [excessCast] at hh
  linarith only [hh]

end WeirdAbundance.BelowCubeArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1 := by
  intro x c p q description
  rcases description with ⟨hc,window,pdef,qdef⟩ | ⟨hc,window,pdef,qdef⟩
  · exact WeirdAbundance.VariableCArithmetic.arithmetic_nat x c p q hc window pdef qdef
  · exact WeirdAbundance.BelowCubeArithmetic.arithmetic_nat x c p q hc window pdef qdef
