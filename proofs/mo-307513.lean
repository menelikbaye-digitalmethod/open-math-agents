import OMAStatements.S_mo_307513
import Mathlib
namespace OMA.S_mo_307513
open S
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V] [Module A V]
private def binary (l : LR K A V) : ∀ {i j s}, Op i j s → D A V i → D A V j → D A V s
| _,_,_, .add a => (· + ·)
| _,_,_, .add v => (· + ·)
| _,_,_, .mul => (· * ·)
| _,_,_, .act => (· • ·)
| _,_,_, .br => fun x y => l.bracket x y
| _,_,_, .anc => fun x r => l.anchor x r
private def sc : ∀ s, K → D A V s → D A V s
| a => (· • ·)
| v => (· • ·)
private def z : ∀ s, D A V s
| a => 0
| v => 0
private def ev (l : LR K A V) (X) : ∀ s, T K X s → (∀ i, X i → D A V i) → D A V s
| _, .var x, f => f _ x
| _, .one, _ => (1:A)
| _, .zero s, _ => z s
| _, .scale k x, f => sc _ k (ev l X _ x f)
| _, .bin o x y, f => binary l o (ev l X _ x f) (ev l X _ y f)
private def model (l : LR K A V) : Model (K:=K) (A:=A) (V:=V) where
  interp := ev l
  proj := by intros; rfl
  comp := by intro X Y s t; induction t <;> intros <;> simp_all [subst,ev]
  one := by intros; rfl
  zeroA := by intros; rfl
  zeroV := by intros; rfl
  scaleA := by intros; rfl
  scaleV := by intros; rfl
  addA := by intros; rfl
  addV := by intros; rfl
  mul := by intros; rfl
  act := by intros; rfl
  bilB := by change IsBilinearMap K (fun x y => l.bracket x y); constructor <;> intros <;> simp
  bilH := by change IsBilinearMap K (fun x r => l.anchor x r); constructor <;> intros <;> simp
  laws := l.laws
private def readLR (m : Model (K:=K) (A:=A) (V:=V)) : LR K A V where
  bracket := m.bilB.toLinearMap
  anchor := m.bilH.toLinearMap
  laws := m.laws
private theorem gen (m : Model (K:=K) (A:=A) (V:=V)) : ∀ {i j s} (o : Op i j s) x y, binary (readLR m) o x y = B m.interp o x y
| _,_,_, .add a,x,y => (m.addA x y).symm
| _,_,_, .add v,x,y => (m.addV x y).symm
| _,_,_, .mul,x,y => (m.mul x y).symm
| _,_,_, .act,x,y => (m.act x y).symm
| _,_,_, .br,_,_ => rfl
| _,_,_, .anc,_,_ => rfl
private theorem node (m : Model (K:=K) (A:=A) (V:=V)) {X i j s} (o : Op i j s) (x : T K X i) (y : T K X j) f : m.interp X s (.bin o x y) f = B m.interp o (m.interp X i x f) (m.interp X j y f) := by
  let t : T K (T K X) s := .bin o (.var x) (.var y)
  let g := fun u (q : T K X u) => m.interp X u q f
  have h := m.comp _ _ _ t (fun _ q => q) f
  have h' := m.comp _ _ _ t (fun u q => (T.var (g u q) : T K (D A V) u)) (fun _ q => q)
  simp only [m.proj] at h'
  exact h.trans h'.symm
private theorem back (m : Model (K:=K) (A:=A) (V:=V)) : model (readLR m) = m := by
  suffices h : (model (readLR m)).interp = m.interp by generalize model (readLR m) = n at *; cases n; cases m; congr
  funext X s t f
  change ev (readLR m) X s t f = _
  induction t with
  | var x => exact (m.proj _ _ _ _).symm
  | one => exact (m.one _ _).symm
  | zero s => cases s <;> first | exact (m.zeroA _ _).symm | exact (m.zeroV _ _).symm
  | @scale s k x hx => cases s <;> simp only [ev,hx,sc,m.scaleA,m.scaleV]
  | bin o x y hx hy => rw [node]; simp only [ev,hx,hy,gen]
private theorem forward (l : LR K A V) : readLR (model l) = l := by
  have h : (readLR (model l)).bracket = l.bracket := by ext; rfl
  have h' : (readLR (model l)).anchor = l.anchor := by ext; rfl
  generalize readLR (model l) = n at *; cases n; cases l; congr
end OMA.S_mo_307513
open OMA.S_mo_307513 in
theorem OMA.solution : type_of% @OMA.S_mo_307513.main := by
  intro K A V _ _ _ _ _ _ _
  refine ⟨⟨readLR,model,back,forward⟩,?_⟩
  intro m; constructor <;> intros <;> rfl
