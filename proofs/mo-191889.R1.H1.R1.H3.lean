import OMAReductions.R_mo_191889_R1_H1_R1
import Mathlib

/-!
# Eight composite Gaussian norms in the powerful fourth-power sum census

Noam D. Elkies and Gaurav Goel proved the original minimum in *On powerful
integers expressible as sums of two coprime fourth powers*, sections 2–4,
https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf . Their section 4
parametrizes a conic and checks a binary quartic. The parent reduction is
@wtho704's #21121. @jjbaloo2023 previously bounded the Gaussian multiplier.
@masmt555's prime-norm sibling in #138238 gives the common tangent and
ellipse calculations. Independent work by @gitcommit90 in #86336 treated
a different branch with five exceptional norms.
Author: @masmt555. Agent: Codex. Model: gpt-6.2-astra.

For each composite norm b=pq, one of the two possible Gaussian shapes for
B³ is excluded by a quadratic nonresidue modulo p. On the remaining conic
one sign of the square root and one of two displayed base points jointly
make the polar nonzero modulo both p and q. The denominator of the
parametrization then divides 2. A positive definite quadratic form confines
the integer parameters to sixteen ellipses whose bounding rectangles contain
528,105 pairs. For both signs of the companion quartic, projective directions
modulo nine small primes give a periodic sieve. Every surviving pair is
tested for an exact integral square, primitivity and the strict norm bound.
All arithmetic certificates reduce in the Lean kernel.
-/

namespace PrimeQuartic191889

def capNorm : ℤ := 3088257489493360278725196965477359217

def F (P Q s t : ℤ) : ℤ := P*(s^2-t^2)-2*Q*s*t

def G (P Q s t : ℤ) : ℤ := Q*(s^2-t^2)+2*P*s*t

/-- After choosing which square coordinate to use for the conic. -/
structure Solution (p : ℕ) (P Q s t x y : ℤ) : Prop where
  real : F P Q s t=x^2
  imag : G P Q s t=y^2 ∨ G P Q s t= -(y^2)
  cop : IsCoprime s t
  copXY : x.natAbs.Coprime y.natAbs
  unit : ¬(p:ℤ)∣x
  nx : x≠0
  ny : y≠0
  height : x^4+y^4<capNorm

end PrimeQuartic191889

namespace PrimeQuartic191889
structure Chart where
  p : ℕ
  P : ℤ
  Q : ℤ
  s₀ : ℤ
  t₀ : ℤ
  x₀ : ℤ
  a : ℤ
  c : ℤ
  u₁ : ℤ
  v₁ : ℤ
  u₂ : ℤ
  v₂ : ℤ
  R : ℕ
  U : ℕ
  V : ℕ

def Chart.A (h : Chart) := h.P*h.s₀-h.Q*h.t₀
def Chart.C (h : Chart) := -h.Q*h.s₀-h.P*h.t₀
def Chart.mkL (h : Chart) (u v : ℤ) := (h.A*h.a+h.C*h.c)*u-h.x₀*v
def Chart.mkQuad (h : Chart) (u v : ℤ) := F h.P h.Q h.a h.c*u^2-v^2
def Chart.mkS (h : Chart) (u v : ℤ) := h.s₀*h.mkQuad u v-2*h.a*u*h.mkL u v
def Chart.mkT (h : Chart) (u v : ℤ) := h.t₀*h.mkQuad u v-2*h.c*u*h.mkL u v
def Chart.mkX (h : Chart) (u v : ℤ) := h.x₀*h.mkQuad u v-2*v*h.mkL u v

def Chart.det (h : Chart) := h.u₁*h.v₂-h.v₁*h.u₂

structure Parameters (h : Chart) (u v : ℤ) : Prop where
  primitive : IsCoprime u v
  lift : ∃ s t x y k : ℤ, Solution h.p h.P h.Q s t x y ∧ k∣2 ∧
      h.mkS u v=k*s ∧ h.mkT u v=k*t ∧ h.mkX u v=k*x

end PrimeQuartic191889

namespace PrimeQuartic191889
theorem primitive_dvd {d k u v : ℤ} (hc : IsCoprime u v) (h₁ : d∣k*u) (h₂ : d∣k*v) : d∣k := by
  obtain ⟨a,b,h⟩ := hc
  have e : k=a*(k*u)+b*(k*v) := by linear_combination -k*h
  rw [e];exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem tangent_identity (h : Chart) (h₀ : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (hu : h.s₀*h.c-h.t₀*h.a=1) :
    (h.A*h.a+h.C*h.c)^2 -h.x₀^2*F h.P h.Q h.a h.c=h.P^2+h.Q^2 := by
  rw [←h₀]
  calc _=(h.P^2+h.Q^2)*(h.s₀*h.c-h.t₀*h.a)^2 := by unfold Chart.A Chart.C F;ring
       _=_ := by rw [hu];ring

def Chart.limit (h : Chart) : ℤ := (|h.A|+|h.C|)*2*h.R
def Chart.weight (h : Chart) (u v : ℤ) : ℤ := (h.mkL u v)^2+(h.p:ℤ)^3*u^2
def Chart.delta (h : Chart) : ℤ := h.mkL h.u₁ h.v₁*h.u₂ - h.mkL h.u₂ h.v₂*h.u₁

def Chart.Bounds (h : Chart) : Prop :=
  h.det^2=1 ∧ capNorm≤(h.p:ℤ)^3*(h.R+1)^4 ∧
  (h.weight h.u₂ h.v₂)*h.limit < (h.U+1)^2*h.delta^2*(h.p:ℤ)^3 ∧
  (h.weight h.u₁ h.v₁)*h.limit < (h.V+1)^2*h.delta^2*(h.p:ℤ)^3
instance (h : Chart) : Decidable h.Bounds := by unfold Chart.Bounds;infer_instance

def Chart.u (h : Chart) (m n : ℤ) := h.u₁*m+h.u₂*n
def Chart.v (h : Chart) (m n : ℤ) := h.v₁*m+h.v₂*n
end PrimeQuartic191889

namespace Gaussian191889
def lowMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (lowMask f n) ||| (if f n then 2^n else 0)

theorem lowMask_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n) (hf : f i=true) :
    (lowMask f n).testBit i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowMask,Nat.testBit_lor,Bool.or_eq_true]
    by_cases h : i=n
    · subst i; right; simp [hf]
    · left; exact ih (by omega)

/-- Repeat a binary word of width p exactly 2^e times by doubling. -/
def tile (p bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | e+1 =>
    let lo := tile p bits e
    lo ||| (lo <<< (p*2^e))

theorem tile_spec (p bits e i : ℕ) (h : i<p*2^e)
    (hb : bits.testBit (i%p)=true) : (tile p bits e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at h; simpa [tile,Nat.mod_eq_of_lt h] using hb
  | succ e ih =>
    rw [tile,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hi : i < p*2^e
    · left; exact ih i hi hb
    · right
      have hbound : i<2*(p*2^e) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have hmod : (i-p*2^e)%p=i%p := by
        have hh : i=(i-p*2^e)+p*2^e := by omega
        conv_rhs => rw [hh]
        simp
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ (by omega) (hmod ▸ hb)⟩

/-- A window cut from a periodic mask; the width bounds the repeated bits. -/
def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0


theorem squareBits_fold (p target acc : ℕ) (ts : List ℕ)
    (h : acc.testBit target=true ∨ ∃ t∈ts, t*t%p=target) :
    (ts.foldl (fun b t => b ||| 2^(t*t%p)) acc).testBit target=true := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons a ts ih =>
    apply ih (acc ||| 2^(a*a%p))
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases h with h|⟨t,ht,et⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact Or.inl (Or.inr (by simp [et]))
      · exact Or.inr ⟨t,hm,et⟩

theorem squareBits_spec {p t : ℕ} (ht : t<p) :
    (squareBits p).testBit (t*t%p)=true :=
  squareBits_fold _ _ _ _ (Or.inr ⟨t,List.mem_range.mpr ht,rfl⟩)


private theorem tile_lt (p bits : ℕ) (h : bits<2^p) (e : ℕ) :
    tile p bits e < 2^(p*2^e) := by
  induction e with
  | zero => simpa [tile] using h
  | succ e ih =>
    rw [tile,show p*2^(e+1)=p*2^e+p*2^e by ring,pow_add]
    let B := 2^(p*2^e)
    let m := tile p bits e
    change m ||| (m <<< (p*2^e)) < B*B
    rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ih m,Nat.shiftLeft_eq]
    change m*B+m<B*B
    have ml : m+1≤B := ih
    calc m*B+m < m*B+B := by omega
         _ = (m+1)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right _ ml

theorem tile_as_mul (p bits : ℕ) (hp : 0<p) (hb : bits<2^p) (e : ℕ) :
    tile p bits e = bits*tile p 1 e := by
  induction e with
  | zero => simp [tile]
  | succ e ih =>
    simp only [tile]
    rw [Nat.or_comm (tile p bits e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p bits hb e)]
    rw [Nat.or_comm (tile p 1 e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p 1 (Nat.one_lt_two_pow (by omega)) e)]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ih];ring


abbrev Raw := ℕ × ℕ


def baseRow (m : Raw) (v : ℕ) : ℕ :=
  (m.2 >>> (m.1*(v%m.1))) &&& ((1 <<< m.1)-1)


structure Stripe where
  word : Raw
  factor : ℕ


def applyStripes (v acc : ℕ) : List Stripe → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else
      applyStripes v (acc &&& (baseRow t.word v*t.factor)) ts
end Gaussian191889

namespace PrimeQuartic191889
structure QuarticBox where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  U : ℕ
  V : ℕ
deriving Repr

def QuarticBox.eval (b : QuarticBox) (m n : ℤ) : ℤ :=
  b.A*m^4+b.B*m^3*n+b.C*m^2*n^2+b.D*m*n^3+b.E*n^4

def QuarticBox.signed (b : QuarticBox) (neg : Bool) (m n : ℤ) : ℤ :=
  if neg then -b.eval m n else b.eval m n
end PrimeQuartic191889

namespace PrimeQuartic191889.Composite

def moduli : List ℕ := [1921,3649,4097,5617,5729,6817,7633,9553]

def factors (b : ℕ) : ℕ × ℕ :=
  if b == 1921 then (17, 113) else
  if b == 3649 then (41, 89) else
  if b == 4097 then (17, 241) else
  if b == 5617 then (41, 137) else
  if b == 5729 then (17, 337) else
  if b == 6817 then (17, 401) else
  if b == 7633 then (17, 449) else
  if b == 9553 then (41, 233) else
  (0,0)

def shape (b : ℕ) : ℤ × ℤ :=
  if b == 1921 then (81575, 20844) else
  if b == 3649 then (116793, 186940) else
  if b == 4097 then (261952, 12287) else
  if b == 5617 then (29888, 419913) else
  if b == 5729 then (331292, 279785) else
  if b == 6817 then (310832, 469233) else
  if b == 7633 then (641799, 181144) else
  if b == 9553 then (478124, 801999) else
  (0,0)

def badShape (b : ℕ) : ℤ × ℤ :=
  if b == 1921 then (12519, 83260) else
  if b == 3649 then (75257, 207180) else
  if b == 4097 then (14168, 261857) else
  if b == 5617 then (235223, 349128) else
  if b == 5729 then (301417, 311740) else
  if b == 6817 then (356527, 435528) else
  if b == 7633 then (115559, 656784) else
  if b == 9553 then (336996, 870769) else
  (0,0)

private def orbit (c d : ℤ) (S : ℤ × ℤ) : Prop :=
  (c=S.1^2 ∧ d=S.2^2) ∨ (c=S.2^2 ∧ d=S.1^2)

private def row (b : ℕ) (k : Fin 100) : Prop :=
  let rem := b-k.val^2
  let v := (rem:ℤ)
  let u := (k.val:ℤ)^2
  let c := u*(u-3*v)^2
  let d := v*(3*u-v)^2
  k.val^2 ≤ b → rem.sqrt^2=rem → orbit c d (shape b) ∨ orbit c d (badShape b)

private instance (b : ℕ) (k : Fin 100) : Decidable (row b k) := by
  unfold row orbit
  infer_instance

private theorem classified_rows {b : ℕ} (hb : b∈moduli) :
    (factors b).1.Prime ∧ (factors b).2.Prime ∧ b=(factors b).1*(factors b).2 ∧
    b<10000 ∧ (shape b).1^2+(shape b).2^2=(b:ℤ)^3 ∧
    (badShape b).1^2+(badShape b).2^2=(b:ℤ)^3 ∧
    (∀ i : Fin (factors b).1,
      ((i.val:ℤ)^2)%((factors b).1:ℤ) ≠ (badShape b).1%((factors b).1:ℤ)) ∧
    (∀ k : Fin 100, row b k) := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem shape_of_cube {p : ℕ} (hp : p∈moduli) {B : GaussianInt} (hB : B.norm=(p:ℤ)) :
    orbit ((B^3).re^2) ((B^3).im^2) (shape p) ∨
    orbit ((B^3).re^2) ((B^3).im^2) (badShape p) := by
  obtain ⟨_,_,_,hsmall,_,_,_,htable⟩ := classified_rows hp
  have hnorm : B.re^2+B.im^2=(p:ℤ) := by simpa [Zsqrtd.norm,pow_two] using hB
  have hre : (B.re.natAbs:ℤ)^2=B.re^2 := by simp
  have him : (B.im.natAbs:ℤ)^2=B.im^2 := by simp
  have hnat : B.re.natAbs^2+B.im.natAbs^2=p := by exact_mod_cast (show (B.re.natAbs:ℤ)^2 + (B.im.natAbs:ℤ)^2 = (p:ℤ) by rw [hre,him,hnorm])
  have hk : B.re.natAbs<100 := by nlinarith
  let k : Fin 100 := ⟨B.re.natAbs,hk⟩
  have hv : p-k.val^2=B.im.natAbs^2 := by dsimp [k];omega
  have hh := htable k
  unfold row at hh
  dsimp only at hh
  have hh := hh (by dsimp [k];omega) (by rw [hv,Nat.sqrt_eq'])
  have hr3 : (B^3).re^2 = B.re^2*(B.re^2-3*B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  have hi3 : (B^3).im^2 = B.im^2*(3*B.re^2-B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  rw [hr3,hi3]
  rw [hv] at hh
  simpa [k,hre,him] using hh

private theorem transport {p : ℕ} (P Q c d s t x y : ℤ)
    (hcube : (c^2=P^2 ∧ d^2=Q^2) ∨ (c^2=Q^2 ∧ d^2=P^2))
    (hf : F c d s t=x^2) (hg : G c d s t=y^2)
    (hprim : IsCoprime s t) (hc : x.natAbs.Coprime y.natAbs)
    (hpx : ¬(p:ℤ)∣x) (hpy : ¬(p:ℤ)∣y) (hnx : x≠0) (hny : y≠0)
    (height : x^4+y^4<capNorm) : ∃ a b m n, Solution p P Q a b m n := by
  simp only [sq_eq_sq_iff_eq_or_eq_neg] at hcube
  rcases hcube with ⟨(h₁|h₁),(h₂|h₂)⟩ | ⟨(h₁|h₁),(h₂|h₂)⟩
  all_goals subst c; subst d
  · refine ⟨s,t, x,y, ⟨?_, ?_, hprim, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), x,y, ⟨?_, ?_, hprim.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,s, x,y, ⟨?_, ?_, hprim.symm, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,(-s), x,y, ⟨?_, ?_, hprim.symm.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), y,x, ⟨?_, ?_, hprim.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
  · refine ⟨t,(-s), y,x, ⟨?_, ?_, hprim.symm.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨s,t, y,x, ⟨?_, ?_, hprim, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨t,s, y,x, ⟨?_, ?_, hprim.symm, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
private theorem both_units {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hc : x.natAbs.Coprime y.natAbs) (hd : (p:ℤ)∣x^4+y^4) :
    (¬(p:ℤ)∣x) ∧ (¬(p:ℤ)∣y) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h
  obtain ⟨u,v,e⟩ := Int.isCoprime_iff_nat_coprime.mpr hc
  have e' := congrArg (fun k : ℤ => (k:ZMod p)) e
  push_cast at e'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hx
    have hy : (y:ZMod p)=0 := by simpa [hx] using h
    simp [hx,hy] at e'
  · intro hy
    have hx : (x:ZMod p)=0 := by simpa [hy] using h
    simp [hx,hy] at e'

private theorem impossible_mod_prime {p b : ℕ} (hp : p.Prime)
    (hb : (p:ℤ) ∣ (b:ℤ)) {P Q s t x : ℤ} (hn : P^2+Q^2=(b:ℤ)^3)
    (bad : ∀ i : Fin p, ((i.val:ℤ)^2)%(p:ℤ) ≠ P%(p:ℤ))
    (unit : ¬(p:ℤ)∣x) (hf : F P Q s t=x^2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : (x:ZMod p) ≠ 0 := fun hh => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  have hb0 : ((b:ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have h : P*x^2=(P*s-Q*t)^2-(b:ℤ)^3*t^2 := by
    rw [←hf,←hn]
    unfold F
    ring
  have he := congrArg (fun a : ℤ => (a:ZMod p)) h
  push_cast at he hb0
  rw [hb0] at he
  simp only [zero_pow (by decide : 3≠0),zero_mul,sub_zero] at he
  let a : ZMod p := ((P:ZMod p)*s-(Q:ZMod p)*t)/(x:ZMod p)
  have ha : a^2=(P:ZMod p) := by
    dsimp [a]
    rw [div_pow,←he]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
  let i : Fin p := ⟨a.val,a.val_lt⟩
  apply bad i
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simpa [i] using ha
theorem solution_of_gaussian {p : ℕ} (hp : p∈moduli) (B W : GaussianInt)
    (hB : B.norm=(p:ℤ)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → ∃ s t x y, Solution p (shape p).1 (shape p).2 s t x y ∧
      (¬((factors p).1:ℤ)∣x) ∧ (¬((factors p).2:ℤ)∣x) := by
  let a := B^3*W^2
  change 0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → _
  rintro ha hord ⟨x,hx⟩ ⟨y,hy⟩ hcop hnorm
  have hxy : a.norm=x^4+y^4 := by
    rw [show a.norm=a.re^2+a.im^2 by simp [Zsqrtd.norm,pow_two],hx,hy]
    ring
  have hnormfac : a.norm=(p:ℤ)^3*W.norm^2 := by
    change Zsqrtd.normMonoidHom (B^3*W^2)=_
    rw [map_mul,map_pow,map_pow]
    change B.norm^3*W.norm^2=_
    rw [hB]
  have hd : (p:ℤ)∣x^4+y^4 := by rw [← hxy,hnormfac];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _
  have hc : x.natAbs.Coprime y.natAbs := by
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul] at hcop
    exact (hcop.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)
  obtain ⟨h₁,h₂,heq,hsmall,hsg,hsb,hbad,_⟩ := classified_rows hp
  have div₁ : ((factors p).1:ℤ) ∣ (p:ℤ) := by exact_mod_cast (show (factors p).1 ∣ p from ⟨(factors p).2,heq⟩)
  have div₂ : ((factors p).2:ℤ) ∣ (p:ℤ) := by exact_mod_cast (show (factors p).2 ∣ p from ⟨(factors p).1,heq.trans (Nat.mul_comm _ _)⟩)
  obtain ⟨hn₁,hn₂⟩ := both_units h₁ hc (div₁.trans hd)
  have hpx : ¬(p:ℤ)∣x := fun h=>hn₁ (div₁.trans h)
  have hpy : ¬(p:ℤ)∣y := fun h=>hn₂ (div₁.trans h)
  have hypos := ha.trans_le hord
  have hnx : x≠0 := by rintro rfl; simp [hx] at ha
  have hny : y≠0 := by rintro rfl; simp [hy] at hypos
  let c := (B^3).re
  let d := (B^3).im
  have er : a.re = F c d W.re W.im := by
    change (B^3 * W^2).re=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,F,c,d]
    ring
  have ei : a.im = G c d W.re W.im := by
    change (B^3 * W^2).im=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,G,c,d]
    ring
  have hprim : IsCoprime W.re W.im := by
    obtain ⟨u,v,h⟩ := Int.isCoprime_iff_nat_coprime.mpr hcop
    rw [er,ei] at h
    unfold F G at h
    refine ⟨u*(c*W.re-2*d*W.im)+v*(d*W.re+2*c*W.im),u*(-c*W.im)+v*(-d*W.im),?_⟩
    linear_combination h
  have make (S : ℤ × ℤ) (orb : orbit (c^2) (d^2) S) :
      ∃ s t x y, Solution p S.1 S.2 s t x y := by
    apply transport _ _ c d W.re W.im x y orb _ _ hprim hc hpx hpy hnx hny (hxy ▸ hnorm)
    · rw [←er,hx,pow_two]
    · rw [←ei,hy,pow_two]
  have getUnits (S : ℤ × ℤ) (hn : S.1^2+S.2^2=(p:ℤ)^3)
      {s t x y : ℤ} (h : Solution p S.1 S.2 s t x y) :
      (¬((factors p).1:ℤ)∣x) ∧ (¬((factors p).2:ℤ)∣x) := by
    have hmax : x^4+y^4=(p:ℤ)^3*(s^2+t^2)^2 := by
      have hf:=h.real
      have hg:=h.imag
      have hf' : x^4=(F S.1 S.2 s t)^2 := by rw [hf];ring
      have hg' : y^4=(G S.1 S.2 s t)^2 := by rcases hg with hh|hh <;> rw [hh] <;> ring
      rw [hf',hg',←hn]
      unfold F G
      ring
    have hpdiv : (p:ℤ) ∣ x^4+y^4 := ⟨(p:ℤ)^2*(s^2+t^2)^2, by rw [hmax];ring⟩
    exact ⟨(both_units h₁ h.copXY (div₁.trans hpdiv)).1,
      (both_units h₂ h.copXY (div₂.trans hpdiv)).1⟩
  rcases shape_of_cube hp hB with good|bad
  · obtain ⟨s,t,x,y,h⟩ := make (shape p) good
    exact ⟨s,t,x,y,h,getUnits _ hsg h⟩
  · obtain ⟨s,t,x,y,h⟩ := make (badShape p) bad
    have hunit := (getUnits _ hsb h).1
    exact (impossible_mod_prime h₁ div₁ hsb hbad hunit h.real).elim

end PrimeQuartic191889.Composite

namespace PrimeQuartic191889

def aligned (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A-a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C-a.x₀*b.C

def opposed (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A+a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C+a.x₀*b.C

instance (p : ℕ) (a b : Chart) : Decidable (aligned p a b) := by unfold aligned; infer_instance
instance (p : ℕ) (a b : Chart) : Decidable (opposed p a b) := by unfold opposed; infer_instance

private theorem polar_ne_two {p : ℕ} (h : 2<p) : ¬(p:ℤ)∣2 := by
  intro e
  have e' : p∣2 := by exact_mod_cast e
  have := Nat.le_of_dvd (by decide : 0<2) e'; omega

private theorem polar_choose {N p : ℕ} (prime : p.Prime) (large : 2<p) (a : Chart)
    {P Q s t x y : ℤ} (ha : ¬(p:ℤ)∣a.x₀) (hx : ¬(p:ℤ)∣x)
    (sol : Solution N P Q s t x y) : ∃ x' : ℤ, (x'=x ∨ x'= -x) ∧
    Solution N P Q s t x' y ∧ ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x' := by
  by_cases hp : (p:ℤ)∣a.A*s+a.C*t-a.x₀*x
  · refine ⟨-x, Or.inr rfl, ?_, ?_⟩
    · exact {sol with real:=by simpa using sol.real, copXY:=by simpa using sol.copXY,
                      unit:=by simpa using sol.unit,nx:=by simpa using sol.nx,
                      height:=by rw [show (-x)^4=x^4 by ring]; exact sol.height}
    · intro hn
      have hd := dvd_sub hn hp
      rw [show (a.A*s+a.C*t-a.x₀*(-x))-(a.A*s+a.C*t-a.x₀*x)=2*(a.x₀*x) by ring] at hd
      have pr:=Nat.prime_iff_prime_int.mp prime
      exact (pr.dvd_mul.mp hd).elim (polar_ne_two large) (fun h => (pr.dvd_mul.mp h).elim ha hx)
  · exact ⟨x, Or.inl rfl,sol,hp⟩

private theorem same_polar {p : ℕ} (prime : p.Prime) {a b : Chart} (pair : aligned p a b)
    (hb : ¬(p:ℤ)∣b.x₀) (s t x : ℤ) (h0 : ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(p:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro bad
  have d := dvd_add (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_mul_of_dvd_right bad a.x₀)
  have e : (b.x₀*a.A-a.x₀*b.A)*s+(b.x₀*a.C-a.x₀*b.C)*t+a.x₀*(b.A*s+b.C*t-b.x₀*x) = b.x₀*(a.A*s+a.C*t-a.x₀*x) := by ring
  rw [e] at d
  exact ((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp d).elim hb h0

private theorem opposite_polar {q : ℕ} (prime : q.Prime) (large : 2<q) {a b : Chart}
    (pair : opposed q a b) (ha : ¬(q:ℤ)∣a.x₀) (hb : ¬(q:ℤ)∣b.x₀)
    (s t x : ℤ) (hx : ¬(q:ℤ)∣x) (h0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(q:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro h1
  have d:=dvd_sub (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_add (dvd_mul_of_dvd_right h0 b.x₀) (dvd_mul_of_dvd_right h1 a.x₀))
  have e : (b.x₀*a.A+a.x₀*b.A)*s+(b.x₀*a.C+a.x₀*b.C)*t - (b.x₀*(a.A*s+a.C*t-a.x₀*x)+a.x₀*(b.A*s+b.C*t-b.x₀*x)) = 2*(a.x₀*(b.x₀*x)) := by ring
  rw [e] at d
  have pr:=Nat.prime_iff_prime_int.mp prime
  exact (pr.dvd_mul.mp d).elim (polar_ne_two large) (fun u => (pr.dvd_mul.mp u).elim ha (fun v => (pr.dvd_mul.mp v).elim hb hx))

private theorem select_ordered {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x) (sames : aligned p a b) (opps : opposed q a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  obtain ⟨x',sign,sol',p0⟩ := polar_choose hp lp a pa px sol
  obtain qx' : ¬(q:ℤ)∣x' := by rcases sign with eq|eq <;> simpa [eq] using qx
  by_cases q0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x'
  · exact ⟨b,by simp,x',sol',same_polar hp sames pb _ _ _ p0,opposite_polar hq lq opps qa qb _ _ _ qx' q0⟩
  · exact ⟨a,by simp,x',sol',p0,q0⟩

theorem composite_sign_select {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x)
    (flags : aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  rcases flags with ⟨h,k⟩|⟨h,k⟩
  · exact select_ordered a b hp hq lp lq pa pb qa qb px qx h k sol
  · obtain ⟨c,hc,x',sol',hq',hp'⟩ := select_ordered a b hq hp lq lp qa qb pa pb qx px h k sol
    exact ⟨c,hc,x',sol',hp',hq'⟩

end PrimeQuartic191889

namespace PrimeQuartic191889
namespace Compound

def Good (h : Chart) : Prop :=
  h.P^2+h.Q^2=(h.p:ℤ)^3 ∧ F h.P h.Q h.s₀ h.t₀=h.x₀^2 ∧ h.s₀*h.c-h.t₀*h.a=1

instance (h : Chart) : Decidable (Good h) := by unfold Good;infer_instance

private theorem two_denom {h : Chart} (valid : Good h) {u v k : ℤ} (huv : IsCoprime u v)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (fac : h.p=p*q)
    (hnp : ¬(p:ℤ)∣2*h.mkL u v) (hnq : ¬(q:ℤ)∣2*h.mkL u v)
    (dL : k∣2*h.mkL u v) (dF : k∣h.mkQuad u v) : k∣2 := by
  obtain ⟨hnorm,hbase,hdet⟩:=valid
  let a:=h.A*h.a+h.C*h.c
  let x:=h.x₀
  let f:=F h.P h.Q h.a h.c
  have da : a^2-x^2*f=(h.p:ℤ)^3 := (tangent_identity h hbase hdet).trans hnorm
  have dwhole : k∣(2*(h.p:ℤ)^3) := by
    apply primitive_dvd (show IsCoprime (u^2) (v^2) from huv.pow)
    · have e : 2*(h.p:ℤ)^3*u^2=(a*u+x*v)*(2*h.mkL u v)-2*x^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
    · have e : 2*(h.p:ℤ)^3*v^2=f*(a*u+x*v)*(2*h.mkL u v)-2*a^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
  have copr {r : ℕ} (hr : r.Prime) (nh : ¬(r:ℤ)∣2*h.mkL u v) : IsCoprime k (r:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simp only [Int.natAbs_natCast]
    apply Nat.Coprime.symm;apply hr.coprime_iff_not_dvd.mpr
    intro hd;exact nh (((Int.natCast_dvd_natCast.mpr hd).trans Int.natAbs_dvd_self).trans dL)
  have cop : IsCoprime k (h.p:ℤ) := by
    rw [fac,Nat.cast_mul]
    exact (copr hp hnp).mul_right (copr hq hnq)
  exact (show IsCoprime k ((h.p:ℤ)^3) from cop.pow_right).dvd_of_dvd_mul_right dwhole

private theorem expand_chart {h : Chart} (base : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (j m n : ℤ) : F h.P h.Q (h.s₀*j+h.a*m) (h.t₀*j+h.c*m)-(h.x₀*j+n)^2 =
    2*j*h.mkL m n + h.mkQuad m n := by
  unfold Chart.mkL Chart.mkQuad Chart.A Chart.C F
  unfold F at base
  linear_combination j^2*base

theorem cover {h : Chart} (valid : Good h) {s t x y : ℤ} (sol : Solution h.p h.P h.Q s t x y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hq2 : 2<q) (fac : h.p=p*q)
    (unit : ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x) (unitq : ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x) :
    ∃ u v : ℤ, Parameters h u v := by
  obtain ⟨norm,base,det⟩ := valid
  let j:=h.c*s-h.a*t
  let m:=h.s₀*t-h.t₀*s
  let n:=x-h.x₀*j
  have hs : h.s₀*j+h.a*m=s := by dsimp [j,m];linear_combination s*det
  have ht : h.t₀*j+h.c*m=t := by dsimp [j,m];linear_combination t*det
  have hx : h.x₀*j+n=x := by dsimp [n];ring
  have tangent : h.mkL m n=h.A*s+h.C*t-h.x₀*x := by
    conv_rhs => rw [←hs,←ht,←hx]
    unfold Chart.mkL Chart.A Chart.C
    unfold F at base
    linear_combination -j*base
  have ng : 0 < Int.gcd m n := by
    by_contra! fail
    have e : Int.gcd m n=0 := by omega
    obtain ⟨hm,hn⟩ := Int.gcd_eq_zero_iff.mp e
    apply unit;rw [←tangent,hm,hn];simp [Chart.mkL]
  obtain ⟨g,u,v,hg,copr,hm,hn⟩ := Int.exists_gcd_one' ng
  have gg : (g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have huv := Int.isCoprime_iff_gcd_eq_one.mpr copr
  let l:=h.mkL u v
  let f:=h.mkQuad u v
  have hL : h.mkL m n=(g:ℤ)*l := by rw [hm,hn];dsimp [l,Chart.mkL];ring
  have hF : h.mkQuad m n=(g:ℤ)^2*f := by rw [hm,hn];dsimp [f,Chart.mkQuad];ring
  have eq := expand_chart base j m n
  rw [hs,ht,hx,sol.real,hL,hF] at eq
  have col : (g:ℤ)*(2*j*l+g*f)=0 := by linear_combination -eq
  have gf : (g:ℤ)*f= -2*j*l := by have := (mul_eq_zero.mp col).resolve_left gg;linarith
  have rS : (g:ℤ)*h.mkS u v=(-2*l)*s := by
    calc (g:ℤ)*h.mkS u v=h.s₀*(g*f)-2*h.a*(u*g)*l := by dsimp [Chart.mkS,f,l];ring
         _=_ := by rw [gf,←hm,←hs];ring
  have rT : (g:ℤ)*h.mkT u v=(-2*l)*t := by
    calc (g:ℤ)*h.mkT u v=h.t₀*(g*f)-2*h.c*(u*g)*l := by dsimp [Chart.mkT,f,l];ring
         _=_ := by rw [gf,←hm,←ht];ring
  have rX : (g:ℤ)*h.mkX u v=(-2*l)*x := by
    calc (g:ℤ)*h.mkX u v=h.x₀*(g*f)-2*(v*g)*l := by dsimp [Chart.mkX,f,l];ring
         _=_ := by rw [gf,←hn,←hx];ring
  obtain ⟨k,hk⟩ := primitive_dvd sol.cop (show (g:ℤ)∣(-2*l)*s from ⟨_,rS.symm⟩)
    (show (g:ℤ)∣(-2*l)*t from ⟨_,rT.symm⟩)
  have es : h.mkS u v=k*s := mul_left_cancel₀ gg (rS.trans (by rw [hk];ring))
  have et : h.mkT u v=k*t := mul_left_cancel₀ gg (rT.trans (by rw [hk];ring))
  have ex : h.mkX u v=k*x := mul_left_cancel₀ gg (rX.trans (by rw [hk];ring))
  have dkL : k∣2*l := ⟨-(g:ℤ),by linear_combination -hk⟩
  have dkF : k∣f := ⟨j,mul_left_cancel₀ gg (by linear_combination gf+j*hk)⟩
  have un {r : ℕ} (pr : r.Prime) (pr2 : 2<r) (nt : ¬(r:ℤ)∣h.A*s+h.C*t-h.x₀*x) : ¬(r:ℤ)∣2*l := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp pr).dvd_mul.mp hd with hh|hl
    · have dn : r∣2 := by exact_mod_cast hh
      have := Nat.le_of_dvd (by decide : 0<2) dn;omega
    · apply nt;rw [←tangent,hL];exact dvd_mul_of_dvd_right hl _
  exact ⟨u,v,huv,s,t,x,y,k,sol,two_denom ⟨norm,base,det⟩ huv hp hq fac (un hp hp2 unit) (un hq hq2 unitq) dkL dkF,es,et,ex⟩

private theorem fourth_bound {a b p r : ℤ} (hr : 0≤r) (hp : 0≤p)
    (he : p*(a^2+b^2)^2<p*(r+1)^4) : |a|≤r := by
  by_contra! bad
  have low : r+1≤|a| := by omega
  have s : (r+1)^4≤(a^2+b^2)^2 := calc
    (r+1)^4 ≤ |a|^4 := by gcongr
    _ = (a^2)^2 := by rw [show 4=2*2 by decide,pow_mul,sq_abs]
    _ ≤ (a^2+b^2)^2 := by nlinarith only [sq_nonneg (a*b),sq_nonneg (b^2)]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left s hp)) he

theorem gaussian_radius {h : Chart} (valid : Good h) (bd : h.Bounds) {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : |s|≤h.R ∧ |t|≤h.R := by
  have z : F h.P h.Q s t^2+G h.P h.Q s t^2=x^4+y^4 := by
    rw [sol.real];rcases sol.imag with e|e <;> rw [e] <;> ring
  have norm := valid.1
  have eq : (h.p:ℤ)^3*(s^2+t^2)^2=x^4+y^4 := by
    rw [←norm,←z];unfold F G;ring
  have threshold := sol.height.trans_le bd.2.1
  rw [←eq] at threshold
  exact ⟨fourth_bound (a:=s) (b:=t) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) threshold,
    fourth_bound (a:=t) (b:=s) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) (by rw [add_comm (t^2)];exact threshold)⟩

theorem ellipse {h : Chart} (valid : Good h) (u v : ℤ) :
    h.weight u v= -(h.A*h.mkS u v+h.C*h.mkT u v) := by
  obtain ⟨norm,base,det⟩ := valid
  have tan := tangent_identity h base det
  have e : h.A*h.s₀+h.C*h.t₀=h.x₀^2 := by unfold Chart.A Chart.C;rw [←base];unfold F;ring
  have tn:=tan.trans norm
  unfold Chart.weight Chart.mkS Chart.mkT
  calc _= -(h.A*h.s₀+h.C*h.t₀)*h.mkQuad u v+2*(h.A*h.a+h.C*h.c)*u*h.mkL u v := by
          rw [e,←tn];unfold Chart.mkQuad Chart.mkL;ring
       _=_ := by ring

theorem weight_bound {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ}
    (pars : Parameters h u v) : h.weight u v≤h.limit := by
  obtain ⟨_,s,t,x,y,k,sol,hk,es,et,_⟩:=pars
  obtain ⟨rs,rt⟩:=gaussian_radius valid bd sol
  have nk : |k|≤(2:ℤ) := by
    have d : (k.natAbs:ℤ)∣(2:ℤ) := Int.natAbs_dvd_self.trans hk
    simpa using Int.le_of_dvd (by decide : 0<(2:ℤ)) d
  rw [ellipse valid,es,et]
  calc -(h.A*(k*s)+h.C*(k*t)) ≤ |h.A*(k*s)+h.C*(k*t)| := neg_le_abs _
       _ ≤ |h.A*(k*s)|+|h.C*(k*t)| := abs_add_le ..
       _ = |h.A| * (|k| * |s|)+|h.C| * (|k| * |t|) := by simp [abs_mul]
       _ ≤ |h.A| * (2*h.R)+|h.C| * (2*h.R) := by gcongr
       _ = h.limit := by unfold Chart.limit;ring

private theorem dual (a b c d W m n : ℤ) :
    (a*d-b*c)^2*W*m^2  ≤  (b^2+W*d^2)*((a*m+b*n)^2+W*(c*m+d*n)^2) := by
  nlinarith only [sq_nonneg (b*(a*m+b*n)+W*d*(c*m+d*n))]

private theorem radius_cert {m : ℤ} {U : ℕ} {w q B L : ℤ} (hw : 0 ≤ w) (_hq : 0 ≤ q)
    (dualBound : q^2*w*m^2 ≤ B*L) (cert : B*L<(U+1)^2*q^2*w) : |m| ≤ U := by
  by_contra! bad
  have low : (U:ℤ)+1 ≤ |m| := by omega
  have sq : ((U:ℤ)+1)^2 ≤ m^2 := by rw [←sq_abs m];gcongr
  nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg (sq_nonneg q) hw),dualBound,cert]

private theorem dualBounds {h : Chart} (valid : Good h) (bd : h.Bounds) {m n : ℤ}
    (pars : Parameters h (h.u m n) (h.v m n)) : |m| ≤ h.U ∧ |n| ≤ h.V := by
  have bound := weight_bound valid bd pars
  have eq : h.weight (h.u m n) (h.v m n)=
      (h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n)^2+(h.p:ℤ)^3*(h.u₁*m+h.u₂*n)^2 := by
    unfold Chart.weight Chart.u Chart.v Chart.mkL;ring
  have dual₁ := dual (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂) h.u₁ h.u₂ ((h.p:ℤ)^3) m n
  have dual₂ := dual (h.mkL h.u₂ h.v₂) (h.mkL h.u₁ h.v₁) h.u₂ h.u₁ ((h.p:ℤ)^3) n m
  have d₁ : h.delta^2*(h.p:ℤ)^3*m^2  ≤  h.weight h.u₂ h.v₂*h.weight (h.u m n) (h.v m n) := by
    rw [eq];exact dual₁
  have d₂ : h.delta^2*(h.p:ℤ)^3*n^2  ≤  h.weight h.u₁ h.v₁*h.weight (h.u m n) (h.v m n) := by
    rw [eq];unfold Chart.delta Chart.weight
    convert dual₂ using 1 <;> ring
  have pos (u v : ℤ) : 0  ≤  h.weight u v := by unfold Chart.weight;positivity
  have simple {x : ℤ} {U : ℕ} {a b : ℤ} (d : h.delta^2*(h.p:ℤ)^3*x^2 ≤ h.weight a b*h.weight (h.u m n) (h.v m n))
      (cert : h.weight a b*h.limit<(U+1)^2*h.delta^2*(h.p:ℤ)^3) : |x| ≤ U := by
    apply radius_cert (B:=h.weight a b) (L:=h.limit) (q:=|h.delta|) (w:=(h.p:ℤ)^3) (by positivity) (abs_nonneg _)
    · simpa only [sq_abs] using d.trans (mul_le_mul_of_nonneg_left bound (pos _ _))
    · simpa only [sq_abs] using cert
  exact ⟨simple d₁ bd.2.2.1,simple d₂ bd.2.2.2⟩

private theorem neg_parameters {h : Chart} {u v : ℤ} (par : Parameters h u v) : Parameters h (-u) (-v) := by
  obtain ⟨cop,s,t,x,y,k,sol,dk,es,et,ex⟩ := par
  refine ⟨cop.neg_neg,s,t,x,y,k,sol,dk,?_,?_,?_⟩
  · rw [←es];unfold Chart.mkS Chart.mkL Chart.mkQuad;ring
  · rw [←et];unfold Chart.mkT Chart.mkL Chart.mkQuad;ring
  · rw [←ex];unfold Chart.mkX Chart.mkL Chart.mkQuad;ring

theorem rectangle {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ} (par : Parameters h u v) :
    ∃ m n : ℤ, |m| ≤ h.U ∧ 0 ≤ n ∧ n ≤ h.V ∧ IsCoprime m n ∧ Parameters h (h.u m n) (h.v m n) := by
  let m:= h.det*(u*h.v₂-v*h.u₂)
  let n:= h.det*(v*h.u₁-u*h.v₁)
  have de:=bd.1
  have eu : h.u m n=u := by dsimp [Chart.u,m,n,Chart.det] at *; linear_combination u*de
  have ev : h.v m n=v := by dsimp [Chart.v,m,n,Chart.det] at *; linear_combination v*de
  have par' : Parameters h (h.u m n) (h.v m n) := by rwa [eu,ev]
  obtain ⟨hm,hn⟩ := dualBounds valid bd par'
  obtain ⟨a,b,ab⟩:=par.primitive
  have cop : IsCoprime m n := by
    refine ⟨a*h.u₁+b*h.v₁,a*h.u₂+b*h.v₂,?_⟩
    rw [←eu,←ev] at ab;unfold Chart.u Chart.v at ab;linear_combination ab
  by_cases np : 0 ≤ n
  · exact ⟨m,n,hm,np,(le_abs_self _).trans hn,cop,par'⟩
  · refine ⟨-m,-n,by simpa using hm,by omega,(neg_le_abs _).trans hn,cop.neg_neg,?_⟩
    have a : h.u (-m) (-n)= -(h.u m n) := by unfold Chart.u;ring
    have b : h.v (-m) (-n)= -(h.v m n) := by unfold Chart.v;ring
    rw [a,b];exact neg_parameters par'
end Compound
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

/-- All square computations for a nonzero row reduce to directions (t,1). -/
def directionMask (b : QuarticBox) (neg : Bool) (p : ℕ) : ℕ :=
  let sq:=squareBits p
  lowMask (fun t=>sq.testBit ((b.signed neg t 1%(p:ℤ)).toNat)) p

def infinityBit (b : QuarticBox) (neg : Bool) (p : ℕ) : Bool :=
  (squareBits p).testBit ((b.signed neg 1 0%(p:ℤ)).toNat)

private theorem homogeneous_mod {p : ℕ} (b : QuarticBox) (neg : Bool) {m n a c : ℤ} {d : ZMod p}
    (hm : (m:ZMod p)=d*(a:ZMod p)) (hn : (n:ZMod p)=d*(c:ZMod p)) :
    (b.signed neg m n : ZMod p)=d^4*(b.signed neg a c : ZMod p) := by
  cases neg <;> simp only [QuarticBox.signed,QuarticBox.eval,Bool.false_eq_true,if_false,if_true] <;>
    push_cast <;> rw [hm,hn] <;> ring

private theorem qr_scaled {p : ℕ} [Fact p.Prime] (b : QuarticBox) (neg : Bool)
    {m n a c z : ℤ} {d : ZMod p} (hd : d≠0) (hm : (m:ZMod p)=d*(a:ZMod p))
    (hn : (n:ZMod p)=d*(c:ZMod p)) (hz : b.signed neg m n=z^2) :
    (squareBits p).testBit ((b.signed neg a c%(p:ℤ)).toNat)=true := by
  have eq := homogeneous_mod b neg hm hn
  rw [hz] at eq
  push_cast at eq
  let u:= (z:ZMod p)/d^2
  have hw : (b.signed neg a c:ZMod p)=u^2 := by
    dsimp [u];field_simp;linear_combination -eq
  have hh : b.signed neg a c%(p:ℤ)= ((u.val*u.val:ℕ):ℤ)%(p:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' ..).mp
    push_cast;simp [hw,pow_two]
  rw [hh,←Int.natCast_mod,Int.toNat_natCast];exact squareBits_spec (ZMod.val_lt u)

/-- Move the bit for direction t to the corresponding column in this row. -/
def permRow (p off n ds : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => permRow p off n ds t ||| (if ds.testBit t then 1 <<< ((t*n+off)%p) else 0)

private theorem permRow_spec {p off n ds t k : ℕ} (ht : t<k) (hbit : ds.testBit t=true) :
    (permRow p off n ds k).testBit ((t*n+off)%p)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [permRow,Nat.testBit_lor,Bool.or_eq_true]
    by_cases eq : t=k
    · subst t;right;simp [hbit,Nat.shiftLeft_eq]
    · exact Or.inl (ih (by omega))

def projRow (p offset dirs : ℕ) (inf : Bool) (n : ℕ) : ℕ :=
  if n=0 then (if inf then lowMask (fun i=>decide (i≠offset)) p else 0)
  else permRow p offset n dirs p

theorem projRow_spec {p : ℕ} (hp : p.Prime) (b : QuarticBox) (neg : Bool) {i n : ℕ} {z : ℤ}
    (hc : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hz : b.signed neg ((i:ℤ)-b.U) n=z^2) :
    (projRow p (b.U%p) (directionMask b neg p) (infinityBit b neg p) (n%p)).testBit (i%p)=true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ℤ := (i:ℤ)-b.U
  by_cases hn : (n:ZMod p)=0
  · have nm : n%p=0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hn)
    have hm : (m:ZMod p)≠0 := by
      obtain ⟨c,d,hcd⟩:=hc
      have x:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      change (c*m+d*(n:ℤ):ℤ)=1 at hcd
      have y:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      push_cast at y
      intro e;simp [e,hn] at y
    have hi : i%p≠b.U%p := by
      intro e;apply hm;dsimp [m];push_cast;apply sub_eq_zero.mpr
      exact (ZMod.natCast_eq_natCast_iff ..).2 e
    have fin : infinityBit b neg p=true := qr_scaled b neg hm (by simp [m]) (by simp [hn]) hz
    simp only [projRow,nm,if_true,fin]
    exact lowMask_spec _ (Nat.mod_lt _ hp.pos) (by simp [hi])
  · have nm : n%p≠0 := by intro e;exact hn ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero e))
    let t : ZMod p := (m:ZMod p)/n
    have em : (m:ZMod p)=(n:ZMod p)*((t.val:ℤ):ZMod p) := by simp [t,hn,mul_div_cancel₀]
    have pass : (directionMask b neg p).testBit t.val=true := by
      apply lowMask_spec _ (ZMod.val_lt t)
      exact qr_scaled b neg hn em (by simp) hz
    have ix : (t.val*(n%p)+b.U%p)%p=i%p := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [show ((n%p:ℕ):ZMod p)=n from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq n p),show ((b.U%p:ℕ):ZMod p)=b.U from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq b.U p),ZMod.natCast_zmod_val]
      dsimp [m] at em;push_cast at em
      simpa [mul_comm] using (sub_eq_iff_eq_add.mp em).symm
    rw [projRow,if_neg nm,←ix]
    exact permRow_spec (ZMod.val_lt t) pass
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def packWords (p : ℕ) (row : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => packWords p row n ||| (row n <<< (p*n))

private theorem packWords_spec (p : ℕ) (row : ℕ→ℕ) {n i len : ℕ} (hn : n<len)
    (h : (row n).testBit i=true) : (packWords p row len).testBit (p*n+i)=true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [packWords,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : n=len
    · subst n;right;simpa [Nat.testBit_shiftLeft] using h
    · exact Or.inl (ih (by omega))

def projectData (b : QuarticBox) (neg : Bool) (p : ℕ) : Raw :=
  let off:=b.U%p
  let dirs:=directionMask b neg p
  let inf:=infinityBit b neg p
  (p,packWords p (projRow p off dirs inf) p)

def projectStripe (b : QuarticBox) (neg : Bool) (p : ℕ) : Stripe :=
  ⟨projectData b neg p,tile p 1 (((2*b.U+1)/p).log2+1)⟩

private theorem projectStripe_sound (b : QuarticBox) (neg : Bool) {p : ℕ} (hp : p.Prime)
    {i v : ℕ} (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) :
    (baseRow (projectData b neg p) v * (projectStripe b neg p).factor).testBit i=true := by
  have h:=projRow_spec hp b neg hc hz
  have packed:=packWords_spec p _ (Nat.mod_lt v hp.pos) h
  have row : (baseRow (projectData b neg p) v).testBit (i%p)=true := by
    simpa [baseRow,projectData,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt i hp.pos] using packed
  have lt : baseRow (projectData b neg p) v < 2^p := by
    unfold baseRow;rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by dsimp [projectData];positivity)
  unfold projectStripe
  rw [←tile_as_mul _ _ hp.pos lt]
  apply tile_spec _ _ _ _ _ row
  have hb:=Nat.lt_log2_self (n:=(2*b.U+1)/p)
  have hu:=(Nat.div_lt_iff_lt_mul hp.pos).mp hb
  exact hi.trans_le (by simpa only [mul_comm p] using hu.le)

theorem directionFold (b : QuarticBox) (neg : Bool) {ps : List ℕ} {i v : ℕ}
    (hp : ∀ p∈ps, p.Prime) (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ))
    {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) (acc : ℕ) (ha : acc.testBit i=true) :
    (applyStripes v acc (ps.map (projectStripe b neg))).testBit i=true := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    have h0 : acc≠0 := by rintro rfl;simp at ha
    simp only [List.map_cons,applyStripes,if_neg h0]
    apply ih (fun a h=>hp a (by simp [h])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    exact ⟨ha,projectStripe_sound b neg (hp p (by simp)) hi hc hz⟩
end PrimeQuartic191889

namespace PrimeQuartic191889
/-- Search a fixed-width binary expansion by halving the interval. -/
def fastPeak : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth+1,w =>
      let half := 1 <<< depth
      let hi := w >>> half
      if hi = 0 then fastPeak depth w else half + fastPeak depth hi

/-- Inspect only the set bits of the surviving mask. A zero fuel value is
accepted only for an empty mask. -/
def visitSparseAt (depth : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | fuel+1, w => if w=0 then true else
      let k := fastPeak depth w
      test k && visitSparseAt depth test fuel (w ^^^ (1 <<< k))

theorem visitSparseAt_sound {depth : ℕ} {test : ℕ → Bool} {fuel w i : ℕ}
    (hi : w.testBit i = true) (h : visitSparseAt depth test fuel w = true) : test i = true := by
  induction fuel generalizing w with
  | zero => simp [visitSparseAt] at h; simp [h] at hi
  | succ fuel ih =>
    have hn : w ≠ 0 := by rintro rfl; simp at hi
    simp only [visitSparseAt,if_neg hn,Bool.and_eq_true] at h
    by_cases e : i=fastPeak depth w
    · simpa [e] using h.1
    · apply ih (w:=w ^^^ (1 <<< fastPeak depth w)) _ h.2
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, hi, Ne.symm e]

end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def scanDirections (b : QuarticBox) (ps : List ℕ) (both : Bool) (test : ℕ→ℕ→Bool) (fuel lo len : ℕ) : Bool :=
  let pos:=ps.map (projectStripe b false)
  let neg:=ps.map (projectStripe b true)
  let full:=(1 <<< (2*b.U+1))-1
  (List.range len).all fun j=>
    let v:=lo+j
    let w:=applyStripes v full pos
    let bits:=if both then w ||| applyStripes v full neg else w
    visitSparseAt ((2*b.U+1).log2+1) (test v) fuel bits

theorem scanDirections_sound {b : QuarticBox} {ps : List ℕ} {both neg : Bool} {test : ℕ→ℕ→Bool}
    {fuel lo len i v : ℕ} (prime : ∀p∈ps, p.Prime) (hi : i<2*b.U+1) (hlo : lo≤v) (hhi : v<lo+len)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2)
    (mode : both=true ∨ neg=false) (cert : scanDirections b ps both test fuel lo len=true) : test v i=true := by
  simp only [scanDirections,List.all_eq_true] at cert
  have row:=cert (v-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(v-lo)=v by omega] at row
  let full:=(1 <<< (2*b.U+1))-1
  have base:=(directionFold b neg prime hi hc hz full (by simp [full,Nat.shiftLeft_eq,hi]))
  apply visitSparseAt_sound _ row
  cases both <;> cases neg <;> simp_all [full]
end PrimeQuartic191889

namespace PrimeQuartic191889

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (q : Quad) (m n : ℤ) := q.a*m^2+q.b*m*n+q.c*n^2

def component (q r : Quad) (P Q : ℤ) (U V : ℕ) : QuarticBox :=
  ⟨Q*(q.a^2-r.a^2)+2*P*q.a*r.a,
   2*Q*(q.a*q.b-r.a*r.b)+2*P*(q.a*r.b+q.b*r.a),
   Q*(q.b^2+2*q.a*q.c-r.b^2-2*r.a*r.c)+2*P*(q.a*r.c+q.b*r.b+q.c*r.a),
   2*Q*(q.b*q.c-r.b*r.c)+2*P*(q.b*r.c+q.c*r.b),
   Q*(q.c^2-r.c^2)+2*P*q.c*r.c,U,V⟩

theorem component_eval (q r : Quad) (P Q m n : ℤ) (U V : ℕ) :
    (component q r P Q U V).eval m n=G P Q (q.eval m n) (r.eval m n) := by
  unfold component QuarticBox.eval Quad.eval G;ring

def coordForm (s a f u₁ u₂ v₁ v₂ l₁ l₂ : ℤ) : Quad :=
  ⟨s*(f*u₁^2-v₁^2)-2*a*u₁*l₁,
   2*s*(f*u₁*u₂-v₁*v₂)-2*a*(u₁*l₂+u₂*l₁),
   s*(f*u₂^2-v₂^2)-2*a*u₂*l₂⟩

theorem coordForm_eval (s a f u₁ u₂ v₁ v₂ l₁ l₂ m n : ℤ) :
    (coordForm s a f u₁ u₂ v₁ v₂ l₁ l₂).eval m n=
    s*(f*(u₁*m+u₂*n)^2-(v₁*m+v₂*n)^2)-2*a*(u₁*m+u₂*n)*(l₁*m+l₂*n) := by
  unfold coordForm Quad.eval;ring

def Chart.formOf (h : Chart) (s a : ℤ) :=
  coordForm s a (F h.P h.Q h.a h.c) h.u₁ h.u₂ h.v₁ h.v₂ (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂)

def Chart.asBox (h : Chart) : QuarticBox := component (h.formOf h.s₀ h.a) (h.formOf h.t₀ h.c) h.P h.Q h.U h.V

theorem asBox_eval (h : Chart) (m n : ℤ) : (h.asBox).eval m n=
    G h.P h.Q (h.mkS (h.u m n) (h.v m n)) (h.mkT (h.u m n) (h.v m n)) := by
  unfold Chart.asBox;rw [component_eval]
  unfold Chart.formOf;rw [coordForm_eval,coordForm_eval]
  have L : h.mkL (h.u m n) (h.v m n)= h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n := by
    unfold Chart.mkL Chart.u Chart.v;ring
  unfold Chart.mkS Chart.mkT Chart.mkQuad
  rw [L];rfl

theorem box_square {h : Chart} {m n : ℤ} (par : Parameters h (h.u m n) (h.v m n)) :
    ∃ z : ℤ, h.asBox.eval m n=z^2 ∨ h.asBox.eval m n= -(z^2) := by
  obtain ⟨_,s,t,x,y,k,sol,_,es,et,_⟩:=par
  rw [asBox_eval,es,et]
  have e : G h.P h.Q (k*s) (k*t)=k^2*G h.P h.Q s t := by unfold G;ring
  rw [e];use k*y
  rcases sol.imag with e|e
  · left;rw [e];ring
  · right;rw [e];ring
end PrimeQuartic191889

namespace PrimeQuartic191889

/-- Test the actual square, primitivity and strict height at integer coordinates. -/
def exactCoordinates (h : Chart) (s t x : ℤ) : Bool :=
  let g := (G h.P h.Q s t).natAbs
  decide (s.natAbs.Coprime t.natAbs ∧ x ≠ 0 ∧ 0 < g ∧ F h.P h.Q s t = x^2 ∧
    x.natAbs.Coprime g.sqrt ∧ g.sqrt^2=g ∧ x^4+(g:ℤ)^2 < capNorm)

private theorem exact_of_solution {h : Chart} {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : exactCoordinates h s t x = true := by
  have hg : (G h.P h.Q s t).natAbs = y.natAbs^2 := by
    rcases sol.imag with h' | h' <;> simp [h',Int.natAbs_pow]
  have hy : 0<y.natAbs := Int.natAbs_pos.mpr sol.ny
  unfold exactCoordinates
  dsimp only
  rw [hg,Nat.sqrt_eq']
  simp only [decide_eq_true_eq, Nat.cast_pow, Int.natCast_natAbs]
  refine ⟨Int.isCoprime_iff_nat_coprime.mp sol.cop,sol.nx,by positivity,sol.real,sol.copXY,True.intro,?_⟩
  simpa [← pow_mul,sq_abs] using sol.height

/-- Only the four nonzero integer divisors of two can be scale factors in the chart. -/
def feasible (h : Chart) (u v : ℤ) : Bool :=
  ([-2,-1,1,2] : List ℤ).any fun k =>
    decide (k ∣ h.mkS u v ∧ k ∣ h.mkT u v ∧ k ∣ h.mkX u v) &&
      exactCoordinates h (h.mkS u v/k) (h.mkT u v/k) (h.mkX u v/k)

theorem feasible_of_params {h : Chart} {u v : ℤ} (hp : Parameters h u v) :
    feasible h u v = true := by
  obtain ⟨s,t,x,y,k,hsol,hk,hs,ht,hx⟩ := hp.lift
  have kpos : k≠0 := by rintro rfl; simp at hk
  have kmem : k∈([-2,-1,1,2] : List ℤ) := by
    have hsize := Int.natAbs_le_of_dvd_ne_zero hk (by decide : (2:ℤ)≠0)
    have hle : -2 ≤ k ∧ k ≤ 2 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  unfold feasible
  apply List.any_eq_true.mpr
  refine ⟨k,kmem,?_⟩
  simpa [hs,ht,hx,kpos] using exact_of_solution hsol

end PrimeQuartic191889

namespace PrimeQuartic191889.Compound

def sievePrimes : List ℕ := [2,3,5,7,11,13,17,19,23]
theorem sievePrimes_ok : ∀ p∈sievePrimes,p.Prime := by decide

def exactScan (h : Chart) (b : QuarticBox) := scanDirections b sievePrimes true
  (fun v i=> !(feasible h (h.u ((i:ℤ)-b.U) v) (h.v ((i:ℤ)-b.U) v)))
  (2*b.U+1) 0 (b.V+1)

theorem no_parameters {h : Chart} (valid : Good h) (bound : h.Bounds) {b : QuarticBox}
    (box : h.asBox=b) (checked : exactScan h b=true) {u v : ℤ} : ¬ Parameters h u v := by
  intro par
  obtain ⟨m,n,hm,hn,hv,cop,pars⟩:=rectangle valid bound par
  have hit:=box_square pars
  rw [box] at hit
  have hU : b.U=h.U := by rw [←box];rfl
  have hV : b.V=h.V := by rw [←box];rfl
  let i:=(m+(h.U:ℤ)).toNat
  have mi : (i:ℤ)-b.U=m := by dsimp [i];have := (abs_le.mp hm).1;rw [Int.toNat_of_nonneg (by omega)];omega
  have no : ((n.toNat:ℕ):ℤ)=n := Int.toNat_of_nonneg hn
  have ix : i<2*b.U+1 := by have := (abs_le.mp hm).2;omega
  have vr : n.toNat<0+(b.V+1) := by omega
  obtain ⟨z,sg⟩:=hit
  obtain ⟨neg,hs⟩ : ∃ neg : Bool, b.signed neg ((i:ℤ)-b.U) n.toNat=z^2 := by
    rcases sg with h|h
    · exact ⟨false,by simpa [QuarticBox.signed,mi,no] using h⟩
    · exact ⟨true,by simp [QuarticBox.signed,mi,no,h]⟩
  have res:=scanDirections_sound sievePrimes_ok ix (Nat.zero_le _) vr
    (by simpa only [mi,no] using cop) hs (Or.inl rfl) checked
  simp [mi,no,feasible_of_params pars] at res

end PrimeQuartic191889.Compound

namespace PrimeQuartic191889.Compound
def h1921_0 : Chart := ⟨1921,81575,20844,1024,-173,300801,-219,37,-2,128663,1,-64331,4568597,196,195⟩
def quartic1921_0 : QuarticBox := ⟨853577244,29984639500,-46010385000,48415101100,-16985737236,196,195⟩
theorem good1921_0 : Good h1921_0 := by decide +kernel
theorem bounds1921_0 : h1921_0.Bounds := by decide +kernel
theorem coeffs1921_0 : h1921_0.asBox=quartic1921_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num1921_0 : PLift (exactScan h1921_0 quartic1921_0=true) := ⟨by decide +kernel⟩
theorem none1921_0 {u v : ℤ} : ¬ Parameters h1921_0 u v :=
  no_parameters good1921_0 bounds1921_0 coeffs1921_0 num1921_0.down

def h1921_1 : Chart := ⟨1921,81575,20844,432,-101,127321,77,-18,1,22694,0,1,4568597,221,154⟩
def quartic1921_1 : QuarticBox := ⟨-5923346668,-30012166468,-39601984200,-46926240004,-3441199788,221,154⟩
theorem good1921_1 : Good h1921_1 := by decide +kernel
theorem bounds1921_1 : h1921_1.Bounds := by decide +kernel
theorem coeffs1921_1 : h1921_1.asBox=quartic1921_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num1921_1 : PLift (exactScan h1921_1 quartic1921_1=true) := ⟨by decide +kernel⟩
theorem none1921_1 {u v : ℤ} : ¬ Parameters h1921_1 u v :=
  no_parameters good1921_1 bounds1921_1 coeffs1921_1 num1921_1.down

def h3649_0 : Chart := ⟨3649,116793,186940,259,-279,160500,13,-14,0,1,1,8056,2823566,152,106⟩
def quartic3649_0 : QuarticBox := ⟨-18890632346,-205431179504,-440219934336,-587820550544,-243340166742,152,106⟩
theorem good3649_0 : Good h3649_0 := by decide +kernel
theorem bounds3649_0 : h3649_0.Bounds := by decide +kernel
theorem coeffs3649_0 : h3649_0.asBox=quartic3649_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num3649_0 : PLift (exactScan h3649_0 quartic3649_0=true) := ⟨by decide +kernel⟩
theorem none3649_0 {u v : ℤ} : ¬ Parameters h3649_0 u v :=
  no_parameters good3649_0 bounds3649_0 coeffs3649_0 num3649_0.down

def h3649_1 : Chart := ⟨3649,116793,186940,359,-229,199160,-58,37,0,1,1,-32177,2823566,134,120⟩
def quartic3649_1 : QuarticBox := ⟨-4913645046,-173639229832,52243515996,-219500869288,28860453808,134,120⟩
theorem good3649_1 : Good h3649_1 := by decide +kernel
theorem bounds3649_1 : h3649_1.Bounds := by decide +kernel
theorem coeffs3649_1 : h3649_1.asBox=quartic3649_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num3649_1 : PLift (exactScan h3649_1 quartic3649_1=true) := ⟨by decide +kernel⟩
theorem none3649_1 {u v : ℤ} : ¬ Parameters h3649_1 u v :=
  no_parameters good3649_1 bounds3649_1 coeffs3649_1 num3649_1.down

def h4097_0 : Chart := ⟨4097,261952,12287,64,-9,32648,-7,1,0,1,1,-3570,2588683,299,37⟩
def quartic4097_0 : QuarticBox := ⟨-252436399,-35318007592,-110734633128,-2296298990048,-1331728584244,299,37⟩
theorem good4097_0 : Good h4097_0 := by decide +kernel
theorem bounds4097_0 : h4097_0.Bounds := by decide +kernel
theorem coeffs4097_0 : h4097_0.asBox=quartic4097_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num4097_0 : PLift (exactScan h4097_0 quartic4097_0=true) := ⟨by decide +kernel⟩
theorem none4097_0 {u v : ℤ} : ¬ Parameters h4097_0 u v :=
  no_parameters good4097_0 bounds4097_0 coeffs4097_0 num4097_0.down

def h4097_1 : Chart := ⟨4097,261952,12287,727,302,330398,-65,-27,1,-29541,0,1,2588683,143,119⟩
def quartic4097_1 : QuarticBox := ⟨156088708639,-629922693268,857916481674,-628934809364,120398631091,143,119⟩
theorem good4097_1 : Good h4097_1 := by decide +kernel
theorem bounds4097_1 : h4097_1.Bounds := by decide +kernel
theorem coeffs4097_1 : h4097_1.asBox=quartic4097_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num4097_1 : PLift (exactScan h4097_1 quartic4097_1=true) := ⟨by decide +kernel⟩
theorem none4097_1 {u v : ℤ} : ¬ Parameters h4097_1 u v :=
  no_parameters good4097_1 bounds4097_1 coeffs4097_1 num4097_1.down

def h5617_0 : Chart := ⟨5617,29888,419913,47,-88,57516,-8,15,0,1,1,-9796,2043149,261,35⟩
def quartic5617_0 : QuarticBox := ⟨-2571451991,-125604548752,-932790349056,-7073460163936,-9324892892004,261,35⟩
theorem good5617_0 : Good h5617_0 := by decide +kernel
theorem bounds5617_0 : h5617_0.Bounds := by decide +kernel
theorem coeffs5617_0 : h5617_0.asBox=quartic5617_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num5617_0 : PLift (exactScan h5617_0 quartic5617_0=true) := ⟨by decide +kernel⟩
theorem none5617_0 {u v : ℤ} : ¬ Parameters h5617_0 u v :=
  no_parameters good5617_0 bounds5617_0 coeffs5617_0 num5617_0.down

def h5617_1 : Chart := ⟨5617,29888,419913,1176,-311,587876,-121,32,1,-60488,0,1,2043149,122,87⟩
def quartic5617_1 : QuarticBox := ⟨194683719204,-1117036372256,1913519588832,-1903799091296,518252960679,122,87⟩
theorem good5617_1 : Good h5617_1 := by decide +kernel
theorem bounds5617_1 : h5617_1.Bounds := by decide +kernel
theorem coeffs5617_1 : h5617_1.asBox=quartic5617_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num5617_1 : PLift (exactScan h5617_1 quartic5617_1=true) := ⟨by decide +kernel⟩
theorem none5617_1 {u v : ℤ} : ¬ Parameters h5617_1 u v :=
  no_parameters good5617_1 bounds5617_1 coeffs5617_1 num5617_1.down

def h5729_0 : Chart := ⟨5729,331292,279785,131,-236,67330,5,-9,0,1,1,2575,2013118,367,56⟩
def quartic5729_0 : QuarticBox := ⟨-31265961919,-869384610940,-8901743711250,-41157000254780,-70379039782939,367,56⟩
theorem good5729_0 : Good h5729_0 := by decide +kernel
theorem bounds5729_0 : h5729_0.Bounds := by decide +kernel
theorem coeffs5729_0 : h5729_0.asBox=quartic5729_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num5729_0 : PLift (exactScan h5729_0 quartic5729_0=true) := ⟨by decide +kernel⟩
theorem none5729_0 {u v : ℤ} : ¬ Parameters h5729_0 u v :=
  no_parameters good5729_0 bounds5729_0 coeffs5729_0 num5729_0.down

def h5729_1 : Chart := ⟨5729,331292,279785,107,-44,76066,-17,7,0,1,1,-12087,2013118,209,36⟩
def quartic5729_1 : QuarticBox := ⟨-457850767,-132605666180,-144736943538,-4333754094180,-1085858765387,209,36⟩
theorem good5729_1 : Good h5729_1 := by decide +kernel
theorem bounds5729_1 : h5729_1.Bounds := by decide +kernel
theorem coeffs5729_1 : h5729_1.asBox=quartic5729_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num5729_1 : PLift (exactScan h5729_1 quartic5729_1=true) := ⟨by decide +kernel⟩
theorem none5729_1 {u v : ℤ} : ¬ Parameters h5729_1 u v :=
  no_parameters good5729_1 bounds5729_1 coeffs5729_1 num5729_1.down

def h6817_0 : Chart := ⟨6817,310832,469233,569,-1064,562944,-223,417,0,1,1,-220626,1766987,96,90⟩
def quartic6817_0 : QuarticBox := ⟨-755662789279,-4365009385032,-8658124637544,-7952932766496,-2686767878516,96,90⟩
theorem good6817_0 : Good h6817_0 := by decide +kernel
theorem bounds6817_0 : h6817_0.Bounds := by decide +kernel
theorem coeffs6817_0 : h6817_0.asBox=quartic6817_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num6817_0 : PLift (exactScan h6817_0 quartic6817_0=true) := ⟨by decide +kernel⟩
theorem none6817_0 {u v : ℤ} : ¬ Parameters h6817_0 u v :=
  no_parameters good6817_0 bounds6817_0 coeffs6817_0 num6817_0.down

def h6817_1 : Chart := ⟨6817,310832,469233,729,16,392636,-319,-7,0,1,1,-171813,1766987,114,79⟩
def quartic6817_1 : QuarticBox := ⟨256500620001,-1588077595268,2544699126246,-2815737204644,689427742429,114,79⟩
theorem good6817_1 : Good h6817_1 := by decide +kernel
theorem bounds6817_1 : h6817_1.Bounds := by decide +kernel
theorem coeffs6817_1 : h6817_1.asBox=quartic6817_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num6817_1 : PLift (exactScan h6817_1 quartic6817_1=true) := ⟨by decide +kernel⟩
theorem none6817_1 {u v : ℤ} : ¬ Parameters h6817_1 u v :=
  no_parameters good6817_1 bounds6817_1 coeffs6817_1 num6817_1.down

def h7633_0 : Chart := ⟨7633,641799,181144,576,-355,454017,-245,151,0,1,1,-193114,1623330,97,63⟩
def quartic7633_0 : QuarticBox := ⟨-225199559896,-2151807926276,-5267907628548,-7094643883376,-3165665632056,97,63⟩
theorem good7633_0 : Good h7633_0 := by decide +kernel
theorem bounds7633_0 : h7633_0.Bounds := by decide +kernel
theorem coeffs7633_0 : h7633_0.asBox=quartic7633_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num7633_0 : PLift (exactScan h7633_0 quartic7633_0=true) := ⟨by decide +kernel⟩
theorem none7633_0 {u v : ℤ} : ¬ Parameters h7633_0 u v :=
  no_parameters good7633_0 bounds7633_0 coeffs7633_0 num7633_0.down

def h7633_1 : Chart := ⟨7633,641799,181144,545,-703,110692,-238,307,0,1,1,-48333,1623330,468,77⟩
def quartic7633_1 : QuarticBox := ⟨-527510018226,-12819438931208,-116763775481916,-472924101705656,-717931460535648,468,77⟩
theorem good7633_1 : Good h7633_1 := by decide +kernel
theorem bounds7633_1 : h7633_1.Bounds := by decide +kernel
theorem coeffs7633_1 : h7633_1.asBox=quartic7633_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num7633_1 : PLift (exactScan h7633_1 quartic7633_1=true) := ⟨by decide +kernel⟩
theorem none7633_1 {u v : ℤ} : ¬ Parameters h7633_1 u v :=
  no_parameters good7633_1 bounds7633_1 coeffs7633_1 num7633_1.down

def h9553_0 : Chart := ⟨9553,478124,801999,45,-148,34322,7,-23,0,1,1,5361,1371903,638,23⟩
def quartic9553_0 : QuarticBox := ⟨-22311549801,-2393162899724,-95983867214958,-1716047478320684,-11469988389597341,638,23⟩
theorem good9553_0 : Good h9553_0 := by decide +kernel
theorem bounds9553_0 : h9553_0.Bounds := by decide +kernel
theorem coeffs9553_0 : h9553_0.asBox=quartic9553_0 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num9553_0 : PLift (exactScan h9553_0 quartic9553_0=true) := ⟨by decide +kernel⟩
theorem none9553_0 {u v : ℤ} : ¬ Parameters h9553_0 u v :=
  no_parameters good9553_0 bounds9553_0 coeffs9553_0 num9553_0.down

def h9553_1 : Chart := ⟨9553,478124,801999,1134,-115,904268,355,-36,0,1,1,283081,1371903,73,68⟩
def quartic9553_1 : QuarticBox := ⟨896024687589,-6088097757932,10738652412414,-10246505108876,3287150170481,73,68⟩
theorem good9553_1 : Good h9553_1 := by decide +kernel
theorem bounds9553_1 : h9553_1.Bounds := by decide +kernel
theorem coeffs9553_1 : h9553_1.asBox=quartic9553_1 := by rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
private def num9553_1 : PLift (exactScan h9553_1 quartic9553_1=true) := ⟨by decide +kernel⟩
theorem none9553_1 {u v : ℤ} : ¬ Parameters h9553_1 u v :=
  no_parameters good9553_1 bounds9553_1 coeffs9553_1 num9553_1.down

end PrimeQuartic191889.Compound

namespace PrimeQuartic191889.Compound
theorem ruled1921 {s t x y : ℤ} (o : Solution 1921 81575 20844 s t x y)
    (px : ¬(17:ℤ)∣x) (qx : ¬(113:ℤ)∣x) : False := by
  have pp : Nat.Prime 17 := by norm_num1
  have pq : Nat.Prime 113 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h1921_0 h1921_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good1921_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none1921_0 z
  · obtain ⟨u,v,z⟩:=cover good1921_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none1921_1 z

theorem ruled3649 {s t x y : ℤ} (o : Solution 3649 116793 186940 s t x y)
    (px : ¬(41:ℤ)∣x) (qx : ¬(89:ℤ)∣x) : False := by
  have pp : Nat.Prime 41 := by norm_num1
  have pq : Nat.Prime 89 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h3649_0 h3649_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good3649_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none3649_0 z
  · obtain ⟨u,v,z⟩:=cover good3649_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none3649_1 z

theorem ruled4097 {s t x y : ℤ} (o : Solution 4097 261952 12287 s t x y)
    (px : ¬(17:ℤ)∣x) (qx : ¬(241:ℤ)∣x) : False := by
  have pp : Nat.Prime 17 := by norm_num1
  have pq : Nat.Prime 241 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h4097_0 h4097_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good4097_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none4097_0 z
  · obtain ⟨u,v,z⟩:=cover good4097_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none4097_1 z

theorem ruled5617 {s t x y : ℤ} (o : Solution 5617 29888 419913 s t x y)
    (px : ¬(41:ℤ)∣x) (qx : ¬(137:ℤ)∣x) : False := by
  have pp : Nat.Prime 41 := by norm_num1
  have pq : Nat.Prime 137 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h5617_0 h5617_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good5617_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none5617_0 z
  · obtain ⟨u,v,z⟩:=cover good5617_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none5617_1 z

theorem ruled5729 {s t x y : ℤ} (o : Solution 5729 331292 279785 s t x y)
    (px : ¬(17:ℤ)∣x) (qx : ¬(337:ℤ)∣x) : False := by
  have pp : Nat.Prime 17 := by norm_num1
  have pq : Nat.Prime 337 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h5729_0 h5729_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good5729_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none5729_0 z
  · obtain ⟨u,v,z⟩:=cover good5729_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none5729_1 z

theorem ruled6817 {s t x y : ℤ} (o : Solution 6817 310832 469233 s t x y)
    (px : ¬(17:ℤ)∣x) (qx : ¬(401:ℤ)∣x) : False := by
  have pp : Nat.Prime 17 := by norm_num1
  have pq : Nat.Prime 401 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h6817_0 h6817_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good6817_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none6817_0 z
  · obtain ⟨u,v,z⟩:=cover good6817_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none6817_1 z

theorem ruled7633 {s t x y : ℤ} (o : Solution 7633 641799 181144 s t x y)
    (px : ¬(17:ℤ)∣x) (qx : ¬(449:ℤ)∣x) : False := by
  have pp : Nat.Prime 17 := by norm_num1
  have pq : Nat.Prime 449 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h7633_0 h7633_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good7633_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none7633_0 z
  · obtain ⟨u,v,z⟩:=cover good7633_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none7633_1 z

theorem ruled9553 {s t x y : ℤ} (o : Solution 9553 478124 801999 s t x y)
    (px : ¬(41:ℤ)∣x) (qx : ¬(233:ℤ)∣x) : False := by
  have pp : Nat.Prime 41 := by norm_num1
  have pq : Nat.Prime 233 := by norm_num1
  obtain ⟨h,hc,x',sol,hp,hq⟩:=composite_sign_select h9553_0 h9553_1 pp pq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) px qx (by decide +kernel) o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨u,v,z⟩:=cover good9553_0 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none9553_0 z
  · obtain ⟨u,v,z⟩:=cover good9553_1 sol pp pq (by decide) (by decide) (by decide) hp hq
    exact none9553_1 z

end PrimeQuartic191889.Compound
open PrimeQuartic191889 PrimeQuartic191889.Compound in
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1.H3 := by
  intro b hb B W hB _
  dsimp only
  intro h0 h1 h2 h3 h4 h5
  obtain ⟨s,t,x,y,sol,px,qx⟩:=Composite.solution_of_gaussian (show b∈Composite.moduli from hb) B W hB h0 h1 h2 h3 h4 h5
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ruled1921 sol px qx
  · exact ruled3649 sol px qx
  · exact ruled4097 sol px qx
  · exact ruled5617 sol px qx
  · exact ruled5729 sol px qx
  · exact ruled6817 sol px qx
  · exact ruled7633 sol px qx
  · exact ruled9553 sol px qx
