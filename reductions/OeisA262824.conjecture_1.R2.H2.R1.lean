import OMAReductions.R_OeisA262824_conjecture_1_R2

/-! # Exact local normalization of the weighted-cube minor-arc estimate -/

namespace OMA.R_OeisA262824_conjecture_1_R2_H2_R1

open Finset
open scoped Classical

private abbrev Quad (R : Type*) := R × R × R × R

private def expr {R : Type*} [CommRing R] (m : ℕ) (x : Quad R) : R :=
  x.1^2 + x.2.1^3 + 2*x.2.2.1^3 + (m:R)*x.2.2.2^3

private def rootCard (q : ℕ) [NeZero q] (m n : ℕ) : ℕ :=
  Fintype.card {x : Quad (ZMod q) // expr m x = (n : ZMod q)}

private theorem rootCard_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (h : a.Coprime b) (m n : ℕ) : rootCard (a*b) m n = rootCard a m n * rootCard b m n := by
  let e := ZMod.chineseRemainder h
  let left (x : Quad (ZMod (a*b))) : Quad (ZMod a) :=
    ((e x.1).1, (e x.2.1).1, (e x.2.2.1).1, (e x.2.2.2).1)
  let right (x : Quad (ZMod (a*b))) : Quad (ZMod b) :=
    ((e x.1).2, (e x.2.1).2, (e x.2.2.1).2, (e x.2.2.2).2)
  let join (x : Quad (ZMod a)) (y : Quad (ZMod b)) : Quad (ZMod (a*b)) :=
    (e.symm (x.1,y.1), e.symm (x.2.1,y.2.1), e.symm (x.2.2.1,y.2.2.1),
      e.symm (x.2.2.2,y.2.2.2))
  have hmap (x : Quad (ZMod (a*b))) :
      e (expr m x) = (expr m (left x), expr m (right x)) := by
    simp [expr, left, right, Prod.ext_iff, map_ofNat]
  have heq (x : Quad (ZMod (a*b))) :
      expr m x = (n : ZMod (a*b)) ↔
        expr m (left x) = (n : ZMod a) ∧ expr m (right x) = (n : ZMod b) := by
    rw [← e.injective.eq_iff, hmap, map_natCast]
    simp [Prod.ext_iff]
  unfold rootCard
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  refine
    { toFun := fun x => ⟨⟨left x.val, ((heq x.val).mp x.property).1⟩,
        ⟨right x.val, ((heq x.val).mp x.property).2⟩⟩
      invFun := fun xy => ⟨join xy.1.val xy.2.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (heq _).mpr
    simpa [left,right,join] using And.intro xy.1.property xy.2.property
  · intro x
    apply Subtype.ext
    rcases x with ⟨⟨x1,x2,x3,x4⟩, hx⟩
    simp [left,right,join]
  · intro xy
    rcases xy with ⟨x,y⟩
    apply Prod.ext <;> apply Subtype.ext
    · rcases x with ⟨⟨_,_,_,_⟩,hx⟩
      simp [left,join]
    · rcases y with ⟨⟨_,_,_,_⟩,hy⟩
      simp [right,join]


private def residueCount (q m n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Quad (Fin q))).filter fun x =>
     (x.1.val^2 + x.2.1.val^3 + 2*x.2.2.1.val^3 + m*x.2.2.2.val^3) % q = n % q).card

private theorem residueCount_eq_rootCard (q : ℕ) [NeZero q] (m n : ℕ) :
    residueCount q m n = rootCard q m n := by
  unfold residueCount rootCard
  rw [← Fintype.card_subtype]
  let eqv := (ZMod.finEquiv q).toEquiv.prodCongr
    ((ZMod.finEquiv q).toEquiv.prodCongr
      ((ZMod.finEquiv q).toEquiv.prodCongr (ZMod.finEquiv q).toEquiv))
  have hcast (x : Fin q) : ZMod.finEquiv q x = (x.val : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv q x)]
    congr 1
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  apply Fintype.card_congr (Equiv.subtypeEquiv eqv ?_)
  rintro ⟨x,y,z,w⟩
  change (x.val^2+y.val^3+2*z.val^3+m*w.val^3) % q = n % q ↔
    expr m (ZMod.finEquiv q x, ZMod.finEquiv q y, ZMod.finEquiv q z, ZMod.finEquiv q w) =
      (n : ZMod q)
  simp only [expr, hcast]
  have hc : (((x.val^2+y.val^3+2*z.val^3+m*w.val^3 : ℕ) : ZMod q)) =
      (x.val : ZMod q)^2+(y.val : ZMod q)^3+2*(z.val : ZMod q)^3+
        (m : ZMod q)*(w.val : ZMod q)^3 := by push_cast; rfl
  rw [← hc]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).symm

set_option maxRecDepth 4096 in

private theorem local_count_504 (m n : ℕ) :
    residueCount 504 m n = residueCount 8 m n * residueCount 9 m n * residueCount 7 m n := by
  rw [residueCount_eq_rootCard 504, residueCount_eq_rootCard 8, residueCount_eq_rootCard 9,
    residueCount_eq_rootCard 7]
  change rootCard (72*7) m n = _
  rw [rootCard_mul (show Nat.Coprime 72 7 by decide)]
  congr 1
  exact rootCard_mul (show Nat.Coprime 8 9 by decide) m n


/-- The original minor-arc inequality with the exact local factor computed at 8, 9 and 7. -/
private def compressedBound (m n : ℕ) : Prop :=
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let major := (univ : Finset (ZMod Q)).filter (fun j =>
    ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
  let localCount := residueCount 8 m n * residueCount 9 m n * residueCount 7 m n
  let scale : ℝ := Q * Real.sqrt n * localCount / (7 * 504^3)
  (∑ j ∈ majorᶜ, wave j).re ≥ -scale

/-- The weighted final cube is divisible by three for every input. -/
def H1 : Prop := ∀ m ∈ ({3,6} : Finset ℕ), ∀ n : ℕ, 32768 < n → compressedBound m n

/-- The final cubic coefficient is a unit modulo three. -/
def H2 : Prop := ∀ m ∈ ({4,5} : Finset ℕ), ∀ n : ℕ, 32768 < n → compressedBound m n

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_1_R2.H2 := by
  intro hdiv hunit m hm n hn
  have split : m ∈ ({3,6} : Finset ℕ) ∨ m ∈ ({4,5} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton] at hm ⊢
    omega
  have hb : compressedBound m n := split.elim (fun h => hdiv m h n hn)
    (fun h => hunit m h n hn)
  unfold compressedBound at hb
  rw [← local_count_504] at hb
  exact hb

end OMA.R_OeisA262824_conjecture_1_R2_H2_R1
