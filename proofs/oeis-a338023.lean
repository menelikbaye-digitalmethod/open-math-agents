import OMAStatements.S_oeis_a338023
import Mathlib
open OMA.S_oeis_a338023 Matrix
open scoped BigOperators
private abbrev F := ZMod 2
private def f (q i j : ℕ) : F := if i=0 then 1 else (((i+1)*(j+1)/q : ℕ) : F) + (j+1)*(i+2)
private def s (q n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) F := fun i j => f q i j
private def d (q n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => ((((i:ℕ)+3)*((j:ℕ)+3)/q : ℕ) : ℤ) - ((((i:ℕ)+2)*((j:ℕ)+3)/q : ℕ) : ℤ)
private abbrev red {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) F := (Int.castRingHom F).mapMatrix D
private def Reg {n : ℕ} (A : Matrix (Fin n) (Fin n) F) := ∀ x, A.mulVec x = 0 → x = 0
private theorem reg_unit {n} (A : Matrix (Fin n) (Fin n) F) : Reg A ↔ IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; constructor
  · intro h x y he; apply sub_eq_zero.mp; apply h;rw [Matrix.mulVec_sub, he, sub_self]
  · intro h x hx;apply h;simpa using hx
private theorem reduce_matrix (q n : ℕ) (bound : 2*(n+2)<q) : Reg (s q n) ↔ Reg (red (d q n)) := by
  classical
  let A := s q n
  let B := red (d q n)
  have two : (2:F)=0 := by decide
  have small (i : Fin (n+2)) : 2*((i:ℕ)+1)<q := by omega
  have first (j : Fin (n+2)) : A 0 j = 1 := by simp [A,s,f]
  have second (j : Fin (n+2)) : A (Fin.succ (0:Fin (n+1))) j = (j:ℕ)+1 := by
    simp [A,s,f,Nat.div_eq_of_lt (small j)];ring_nf <;> rw [show (3:F)=1 by decide] <;> ring
  have diff (i : Fin n) (j : Fin (n+2)) : A i.succ.succ j - A (Fin.castSucc i).succ j - A (Fin.succ (0:Fin (n+1))) j =
      ((((i:ℕ)+3)*((j:ℕ)+1)/q:ℕ):F) - ((((i:ℕ)+2)*((j:ℕ)+1)/q:ℕ):F) := by
    rw [second];simp [A,s,f,Fin.val_succ,add_assoc];ring
  have rows (i : Fin n) (x : Fin (n+2) → F) :
      A.mulVec x i.succ.succ - A.mulVec x (Fin.castSucc i).succ - A.mulVec x (Fin.succ (0:Fin (n+1))) = B.mulVec (fun j => x j.succ.succ) i := by
    change (∑ j, A _ j*x j) - (∑ j, A _ j*x j) - (∑ j, A _ j*x j) = ∑ j, B i j*x j.succ.succ
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul,diff];rw [Fin.sum_univ_succ];rw [Fin.sum_univ_succ];
    have ih:=i.isLt
    simp [B,d,Fin.val_succ,Nat.div_eq_of_lt (show (i:ℕ)+3<q by omega),Nat.div_eq_of_lt (show (i:ℕ)+2<q by omega),Nat.div_eq_of_lt (show ((i:ℕ)+3)*2<q by omega),Nat.div_eq_of_lt (show ((i:ℕ)+2)*2<q by omega),add_assoc] <;> norm_cast
  have zero_of_rows (x : Fin (n+2) → F) (h0 : A.mulVec x 0=0) (h1 : A.mulVec x (Fin.succ (0:Fin (n+1)))=0) (hb : B.mulVec (fun j => x j.succ.succ)=0) : A.mulVec x=0 := by
    funext i;induction i using Fin.induction with
    | zero => exact h0
    | succ i hi =>
      cases i using Fin.cases with
      | zero => exact h1
      | succ i =>
        have hr := rows i x;have hz := congrFun hb i
        change _ = 0 at hz; change _ = 0 at hi ⊢
        rw [h1,hz,show A.mulVec x (Fin.castSucc i).succ=0 from hi] at hr;simpa using hr
  have row0 (a b : F) (z : Fin n → F) : A.mulVec (Fin.cons a (Fin.cons b z)) 0 = a+b+∑ j,z j := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,first,add_assoc]
  have row1 (a b : F) (z : Fin n → F) : A.mulVec (Fin.cons a (Fin.cons b z)) (Fin.succ (0:Fin (n+1))) = a+∑ j : Fin n, (((j:ℕ):F)+3)*z j := by
    change (∑ j, A _ j*(Fin.cons a (Fin.cons b z) : Fin (n+2) → F) j) = _
    simp_rw [second];rw [Fin.sum_univ_succ, Fin.sum_univ_succ];simp [Fin.val_succ,add_assoc,two,show (1+1:F)=0 by decide,show (3:F)=1 by decide]
  constructor
  · intro ha z hz
    let a := -(∑ j : Fin n, (((j:ℕ):F)+3)*z j)
    let b := -a-∑ j,z j
    let x : Fin (n+2) → F := Fin.cons a (Fin.cons b z)
    have h := ha x (zero_of_rows x (by rw [show x = Fin.cons a (Fin.cons b z) from rfl, row0]; dsimp [b];ring) (by dsimp only [x];rw [row1];exact neg_add_cancel _) (by change B.mulVec z=0;exact hz));funext i;simpa [x] using congrFun h i.succ.succ
  · intro hb x hx
    let z := fun i : Fin n => x i.succ.succ
    have hz : z=0 := hb z (by funext i;have t := (rows i x).symm;rw [hx] at t;change B.mulVec (fun j => x j.succ.succ) i=0;simpa only [Pi.zero_apply,sub_zero] using t)
    let a := x 0;let b := x (Fin.succ (0:Fin (n+1)))
    have ex : x=Fin.cons a (Fin.cons b z) := by funext i;refine Fin.cases rfl (fun j => ?_) i;exact Fin.cases rfl (fun _ => rfl) j
    have ha:=congrFun hx (Fin.succ (0:Fin (n+1)));have hab:=congrFun hx 0
    rw [ex,row1,hz] at ha;rw [ex,row0,hz] at hab; simp at ha hab; rw [ex,ha,show b=0 by simpa [ha] using hab,hz];funext i;refine Fin.cases rfl (fun j => ?_) i;exact Fin.cases rfl (fun _ => rfl) j

theorem OMA.solution : type_of% @OMA.S_oeis_a338023.main := by
  intro q hp hq
  let n := (q-1)/2-2
  have hn : (q-1)/2 = n+2 := by dsimp [n];omega
  have bound : 2*(n+2)<q := by omega
  have h : (signMatrix q).rank < (q-1)/2 ↔ ¬ IsUnit (signMatrix q) := by
    have hle := (signMatrix q).rank_le_card_width
    let A := signMatrix q
    have key : Function.Surjective A.mulVec ↔ A.rank = Fintype.card (Fin ((q-1)/2)) := by
      rw [← Matrix.coe_mulVecLin, ← LinearMap.range_eq_top, ← Module.finrank_pi F];change _ ↔ Module.finrank F (LinearMap.range A.mulVecLin) = _
      exact ⟨fun e => by rw [e]; exact (Submodule.topEquiv (R := F) (M := _)).finrank_eq, Submodule.eq_top_of_finrank_eq⟩
    change A.rank < _ ↔ ¬ IsUnit A
    rw [← Matrix.mulVec_surjective_iff_isUnit,key];simp only [Fintype.card_fin] at *;change A.rank ≤ _ at hle;omega
  change (signMatrix q).rank < _ ↔ Even |(d q n).det|
  rw [h];have hs : IsUnit (signMatrix q) ↔ IsUnit (s q n) := by
    unfold signMatrix;rw [hn];convert Iff.rfl using 2;ext i j;simp [s,f,Matrix.of_apply]
  rw [hs,← reg_unit,reduce_matrix q n bound,reg_unit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not]
  change ((Int.castRingHom F).mapMatrix (d q n)).det=0 ↔ _
  rw [← RingHom.map_det];simp only [Int.coe_castRingHom];rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [even_iff_two_dvd];simp
