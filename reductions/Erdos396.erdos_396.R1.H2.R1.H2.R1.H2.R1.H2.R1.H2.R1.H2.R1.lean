import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Effective horizons and divisor switching on the exceptional power bands.
The prime-side incidence estimate and endpoint identity are inherited from
the parent reduction (#69456, @sarrazola). Cancelling its factorial scale
and applying a short interval upper sieve gives a polynomial horizon in B!.
The pair-only endpoints fall in a quadratic band. For the composite layer,
a second sieve controls repeated prime factors across the eighteen sites.
The interval estimate uses divisor-sum Möbius inversion and the gcd-totient
identity to diagonalize a square, together with a harmonic lower bound for
squarefree indices. The arithmetic progression count comes from the parent
(which credits @ChristFollower873461 for the one-site square sieve).

Credit: @sarrazola -/
open Finset Erdos396
open scoped Classical BigOperators
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem scale_small_of_smooth {T B A a : ℕ}
    (hi : 36*(T/B+Nat.sqrt (A*T)+1) < a) (cap : a ≤ T) : 1024*A ≤ T := by
  have pos : 0 < T := by omega
  have lower : 36*(Nat.sqrt (A*T)+1) ≤ T := (Nat.mul_le_mul_left 36 (show Nat.sqrt (A*T)+1 ≤ T/B+Nat.sqrt (A*T)+1 by exact Nat.add_le_add_right (Nat.le_add_left _ _) 1)).trans (hi.le.trans cap)
  have pow := Nat.pow_le_pow_left lower 2
  have root := Nat.lt_succ_sqrt' (A*T)
  apply Nat.le_of_mul_le_mul_right (c:=T) _ pos
  nlinarith only [pow,root,Nat.zero_le (A*T)]

/-- Above a computable cutoff in B, the factorial dominates every fixed
exponential 2^(D B), uniformly in the sample horizon. -/
private theorem factorial_dominates {B D : ℕ} (large : 2^(2*D+1) ≤ B) :
    2^(D*B) ≤ B.factorial := by
  let k := B/2
  let m := B-k
  have restore : k+m=B := by dsimp [k,m]; omega
  have half : B ≤ 2*m := by dsimp [m,k]; omega
  have gap : 2^(2*D) ≤ k+1 := by
    rw [pow_succ] at large
    dsimp [k]
    omega
  have exponent : D*B ≤ (2*D)*m := by
    nlinarith only [Nat.mul_le_mul_left D half]
  calc
    2^(D*B) ≤ 2^((2*D)*m) := Nat.pow_le_pow_right (by decide) exponent
    _ = (2^(2*D))^m := pow_mul .. 
    _ ≤ (k+1)^m := Nat.pow_le_pow_left gap m
    _ ≤ k.factorial*(k+1)^m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ B.factorial := restore ▸ Nat.factorial_mul_pow_le_factorial

/-- A sparse prefix cannot account for a dense union by itself. -/
private theorem dense_tail {N m B T : ℕ} {cell : ℕ→Finset ℕ}
    (firstPart : 4*B*((range m).biUnion cell).card ≤ T)
    (whole : T <2*B*((range N).biUnion cell).card) :
    T < 4*B*(((range N).filter (fun j=>m ≤ j)).biUnion cell).card := by
  let P := (range m).biUnion cell
  let Q := ((range N).filter (fun j=>m ≤ j)).biUnion cell
  have inc : (range N).biUnion cell ⊆ P∪Q := by
    intro x hx
    obtain ⟨j,hj,inside⟩ := mem_biUnion.mp hx
    by_cases test : j < m
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr test,inside⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,by omega⟩,inside⟩)
  have bound := Nat.mul_le_mul_left (4*B) ((card_le_card inc).trans (card_union_le ..))
  change 4*B*P.card ≤ T at firstPart
  change T < 4*B*Q.card
  nlinarith only [bound,whole,firstPart]

/-- Entropy of the upper half of the factorial supplies the full B log B
scale, so a linear bound in B log B gives a polynomial horizon in B!. -/
private theorem factorial_log_scale {B : ℕ} (hb : 69 ≤ B) :
    2^(B*Nat.log 2 B) ≤ B.factorial^7 := by
  let L := Nat.log 2 B
  have six : 6 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega : B≠0)).mpr (by norm_num; omega)
  let k := L/4
  have fit : 2*k+1 ≤ L := by dsimp [k]; omega
  have cut : 2^(2*k+1) ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) fit).trans (Nat.pow_log_le_self 2 (by omega))
  have ff := factorial_dominates cut
  have above : L ≤ 7*k := by dsimp [k]; omega
  calc
    _ ≤ 2^((k*B)*7) := Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left B above])
    _ = (2^(k*B))^7 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left ff _

private theorem twice_depth {B : ℕ} (hb : 69 ≤ B) :
    let L := Nat.log 2 B
    let m := 2*(2*L+15)
    m ≤ B ∧ m+1 ≤ 10*L ∧ m ≤ 9*L := by
  intro L m
  have six : 6 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega : B≠0)).mpr (by norm_num; omega)
  have slow (j : ℕ) : 4*(j+6)+30 ≤ 2^(j+6) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+6=(j+6)+1 by omega,pow_succ]
      omega
  have bound := slow (L-6)
  rw [Nat.sub_add_cancel six] at bound
  have ex : 2^L ≤ B := Nat.pow_log_le_self _ (by omega)
  dsimp only [m]
  omega

private theorem param_wide (a : ℕ) : 4*(a+1) ≤ 2^(a+4) := by
  have p := Nat.lt_two_pow_self (n:=a)
  rw [pow_add]
  norm_num
  omega

/-- Effective uniform sparsity for symmetric bands of radius 2^r and the first m powers. A dyadic subdivision makes the cost linear in r. -/
def H1 : Prop :=
  let M := 2431 * Nat.factorial 18
  let n := fun B u : ℕ => M*(B.factorial*(u+1))-1
  let q := fun B u i : ℕ => M/(i+1)*(B.factorial*(u+1))-1
  ∀ B T r m Q e : ℕ, 0 < r → 0 < m → 60 ≤ B → 2^r ≤ M*B.factorial → 2^r*(M*B.factorial) ≤ T →
    4*(m+1) ≤ 2^e →
    let bands := (range m).biUnion fun j => (range T).filter fun u =>
      ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q B u i ∧ p^(j+2) ≤ 2^r*n B u ∧ n B u ≤ 2^r*p^(j+2)
    2^(4*(Q*m*(2*r*2736))+(e+4)*(m+1)) ≤ T → Q*bands.card ≤ T

/-- Divisor switching. Every obstruction has either a comparable prime cofactor
or a composite cofactor with two factors above B. The endpoints supported
only by the first type form a sparse quadratic band. -/
def H2 : Prop := ∀ B T : ℕ,
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let R := S.filter fun u => ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ digits u i p (q u i/p)
  let pairs := S.filter fun u => ∃ i < 18, ∃ p w : ℕ, p.Prime ∧ B < p ∧ w.Prime ∧ B < w ∧
    p ≤ (i+1)*w ∧ w ≤ 2*(i+1)*p ∧ p*w=q u i ∧ digits u i p w
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  69 ≤ B → 1024*A ≤ T →
    R.card=(pairs\triples).card+triples.card ∧
    (2^(748800*B) ≤ T → 4*B*(pairs\triples).card ≤ T)

/-- A uniform square sieve across all eighteen sites. The repeated-prime
endpoints occupy at most a quarter of the T/B error allowance. -/
def H3 : Prop :=
  ∀ B T : ℕ,
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  ∀ J, 4096 ≤ J → 2^J ≤ B → 1024*A ≤ T → 4*B*E.card ≤ T

/-- The bounded-horizon carry estimate after the prime and composite cofactors
are separated. For exceptional horizons the upper power bands must still
be dense after removing any admissible initial segment of exponents. Count
the remaining composite obstructions separately on the squarefree rows
and on the rows with at least one repeated prime. -/
def H4 : Prop := ∀ B T : ℕ,
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let pairs := S.filter fun u => ∃ i < 18, ∃ p w : ℕ, p.Prime ∧ B < p ∧ w.Prime ∧ B < w ∧
    p ≤ (i+1)*w ∧ w ≤ 2*(i+1)*p ∧ p*w=q u i ∧ digits u i p w
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  Nat.log B.factorial T < 7*(72*C+20) →
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) →
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (∀ m ≤ 2*h, m=0 ∨ 2^(2*(16*m*C+2*(m+8))+1) ≤ B →
    T < (if m=0 then 2*B else 4*B)*(deep m).card) →
  (2^(748800*B) ≤ T → 4*B*(pairs\triples).card ≤ T) →
  (∀ J, 4096 ≤ J → 2^J ≤ B → 4*B*E.card ≤ T) →
  (pairs\triples).card+((triples\E).card+(triples∩E).card)+T/(2*B) ≤ S.card/2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro sparse classify square finite B T M A n q S h bands R feasible dense exceptional
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  have cap : S.card ≤ T := (card_filter_le ..).trans (card_range T).le
  have scale := scale_small_of_smooth dense cap
  have hb : 60 ≤ B := by have := feasible.1; omega
  have full (a : ℕ) (ha : 0 < a) (Q : ℕ) (high : 2^(4*(Q*a*C)+(a+8)*(a+1)) ≤ T) :
      Q*((range a).biUnion cell).card ≤ T := by
    have fit : 2^10 ≤ A := (show 2^10 ≤ M by decide).trans (Nat.le_mul_of_pos_right M (Nat.factorial_pos _))
    exact sparse B T 10 a Q (a+4) (by decide) ha hb fit scale (param_wide _) high
  have total : T < 2*B*((range (2*h)).biUnion cell).card := Nat.lt_of_not_ge exceptional
  have hp : 0 < 2*h := by dsimp [h]; positivity
  have hl := twice_depth feasible.1
  let L := Nat.log 2 B
  have small : 2*h ≤ B ∧ 2*h+1 ≤ 10*L ∧ 2*h ≤ 9*L := hl
  have short : T < B.factorial^(7*(72*C+20)) := by
    have max : (2*h+8)*(2*h+1) ≤ (2*B)*(10*L) :=
      Nat.mul_le_mul (by have := small.1; omega) small.2.1
    have exp : 4*((2*B)*(2*h)*C)+(2*h+8)*(2*h+1) ≤ (B*L)*(72*C+20) := by
      have lead := Nat.mul_le_mul_left (8*B*C) small.2.2
      nlinarith only [max,lead]
    have ff := Nat.pow_le_pow_left (factorial_log_scale feasible.1) (72*C+20)
    rw [←pow_mul,←pow_mul] at ff
    by_contra! ge
    have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) exp).trans (ff.trans ge)
    exact (Nat.not_le_of_lt total) (full _ hp (2*B) lim)
  have bp : 1 < B.factorial := (show 1 < Nat.factorial 2 by decide).trans_le (Nat.factorial_le (by omega))
  have tz : T≠0 := by have p := Nat.mul_pos (by decide : 0 < 1024) (Nat.mul_pos (by decide : 0 < M) (Nat.factorial_pos B)); change 0 < 1024*A at p; omega
  have loglim := (Nat.log_lt_iff_lt_pow bp tz).mpr short
  have classified := classify B T feasible.1 scale
  obtain ⟨exactCount,single⟩ := classified
  rw [exactCount]
  have res := finite B T loglim feasible dense ?_ single (fun J hj huge => square B T J hj huge scale)
  · simpa only [card_sdiff_add_card_inter] using res
  · intro m hm choice
    by_cases zero : m=0
    · subst m
      change T < (if (0:ℕ)=0 then 2*B else 4*B)*(deep 0).card
      simpa [deep] using total
    · have high := choice.resolve_left zero
      have fact := factorial_dominates high
      have fA : B.factorial ≤ A := Nat.le_mul_of_pos_left _ (by decide)
      have fromFact := fact.trans (fA.trans (by omega : A ≤ T))
      have long : 2^(4*((4*B)*m*C)+(m+8)*(m+1)) ≤ T := by
        apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans fromFact
        change 4*((4*B)*m*C)+(m+8)*(m+1) ≤ (16*m*C+2*(m+8))*B
        have len : m+1 ≤ 2*B := by have := small.1; omega
        have rest := Nat.mul_le_mul_left (m+8) len
        nlinarith only [rest]
      have first := full m (Nat.pos_of_ne_zero zero) (4*B) long
      change T < (if m=0 then 2*B else 4*B)*(deep m).card
      simpa only [if_neg zero] using dense_tail first total

/-- Restricting to the explicit horizons and large high-order strips preserves
the full target once the unconditional estimates are supplied. -/
theorem converse : H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H4 := by
  classical
  intro classify orig B T M A n q S h digits pairs triples C cell deep E _short feasible dense tails _single _rep
  have cap : S.card ≤ T := (card_filter_le ..).trans (card_range T).le
  have scale := scale_small_of_smooth dense cap
  obtain ⟨count,_⟩ := classify B T feasible.1 scale
  have all := tails 0 (Nat.zero_le _) (Or.inl rfl)
  have ex : ¬2*B*((range (2*h)).biUnion cell).card ≤ T := by simpa [deep] using all
  have out := orig B T feasible dense ex
  simpa only [count,card_sdiff_add_card_inter] using out

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
