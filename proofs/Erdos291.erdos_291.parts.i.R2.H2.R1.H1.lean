import OMAReductions.R_Erdos291_erdos_291_parts_i_R2_H2_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log

/-! Simultaneous leading-digit windows by recurrence of a finite colouring of powers of two. -/

-- Credit: @Aranduil
namespace WindowProof

private def bin (p n : ℕ) := 4*n / p ^ Nat.log p n

private lemma bin_lt {p n : ℕ} (hp : 1 < p) : bin p n < 4*p := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < p) _)).mpr
  have hn := Nat.lt_pow_succ_log_self hp n
  rw [pow_succ] at hn
  nlinarith only [Nat.mul_lt_mul_of_pos_left hn (by decide : 0<4)]

private lemma bin_control {x b f a q : ℕ} (hb : 0 < b) (hf : 0 < f) (ha : 0 < a)
    (hq : 4 ≤ q) (hi : 4*x/b=q) (hj : 4*(2*a*x)/(b*f)=q) :
    2*f ≤ 5*a ∧ 3*a < 2*f := by
  have lo : q*b ≤ 4*x := hi ▸ Nat.div_mul_le_self _ _
  have lt1 : 4*x < (q+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have lo2 : q*(b*f) ≤ 4*(2*a*x) := hj ▸ Nat.div_mul_le_self _ _
  have lt2 : 4*(2*a*x) < (q+1)*(b*f) := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb hf)).mp (by omega)
  have h1 : q*f < 2*a*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    nlinarith only [lo2,Nat.mul_lt_mul_of_pos_left lt1 (by positivity : 0<2*a)]
  have h2 : 2*a*q < (q+1)*f := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    nlinarith only [lt2,Nat.mul_le_mul_left (2*a) lo]
  constructor
  · by_contra! h
    nlinarith only [h1,Nat.mul_le_mul_right a hq,
      Nat.mul_lt_mul_of_pos_left h (by omega : 0 < q)]
  · by_contra! h
    nlinarith only [h2,Nat.mul_le_mul_right f (show 3 ≤ q by omega),
      Nat.mul_le_mul_left q h]

private lemma equal_bins {i j p : ℕ} (hp : 1 < p) (hij : i < j)
    (h : bin p (2^i)=bin p (2^j)) :
    ∀ n : ℕ, 5*2^(j-i-1) ≤ 2*n → n ≤ 3*2^(j-i-1) → n / p ^ Nat.log p n = 1 := by
  intro n hnlo hnhi
  let k := Nat.log p (2^i)
  let l := Nat.log p (2^j)
  have hkl : k ≤ l := Nat.log_mono_right (Nat.pow_le_pow_right (by decide : 0<2) hij.le)
  let a := 2^(j-i-1)
  let f := p^(l-k)
  let b := p^k
  let q := bin p (2^i)
  have ha : 0<a := by dsimp [a]; positivity
  have hf : 0<f := by dsimp [f]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have e1 : 2^(j-i-1+1+i) = 2*a*2^i := by rw [pow_add,pow_succ]; dsimp [a]; ring
  have e2 : (2:ℕ)^j = 2*a*2^i := by simpa only [show j-i-1+1+i=j by omega] using e1
  have e3 : b*f=p^l := by dsimp [b,f]; rw [←pow_add]; congr 1; omega
  have bnd : b ≤ 2^i := Nat.pow_log_le_self _ (by positivity)
  have hq : 4 ≤ q := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left 4 bnd)
  have hj : 4*(2*a*2^i)/(b*f)=q := by
    rw [←e2,e3]
    exact h.symm
  obtain ⟨le,lt⟩ := bin_control hb hf ha hq rfl hj
  change 5*a ≤ 2*n at hnlo
  change n ≤ 3*a at hnhi
  have en : f ≤ n := by omega
  have upper : n < 2*f := by omega
  have glog : Nat.log p n = l-k := by
    apply (Nat.log_eq_iff (Or.inr ⟨hp,by omega⟩)).mpr
    refine ⟨en,?_⟩
    rw [pow_succ]
    exact upper.trans_le (by change 2*f ≤ f*p; nlinarith only [Nat.mul_le_mul_left f hp])
  rw [glog]
  exact Nat.div_eq_of_lt_le (by simpa using en) (by simpa using upper)

/-- Some previous occurrence of every value of a finite colouring is bounded
by a single constant. The preimage may be infinite. -/
private lemma bounded_representative {C : Type*} [Fintype C] (f : ℕ → C) :
    ∃ B : ℕ, ∀ j, ∃ i ≤ B, f i = f j := by
  classical
  let first (c : C) := if h : ∃ i, f i=c then Nat.find h else 0
  refine ⟨Finset.univ.sup first,?_⟩
  intro j
  have h : ∃ i, f i=f j := ⟨j,rfl⟩
  refine ⟨first (f j),Finset.le_sup (f:=first) (Finset.mem_univ _),?_⟩
  simpa only [first,dif_pos h] using Nat.find_spec h

/-- For every sufficiently large X, one of the good intervals [10t,12t]
has X/D ≤ t ≤ X, with a constant D depending only on the finite prime family. -/
theorem multiplicative_windows (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ D ≥ 1, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ t : ℕ, t ≤ X ∧ X ≤ D*t ∧
      ∀ n : ℕ, 10*t ≤ n → n ≤ 12*t → ∀ p ∈ S, n / p ^ Nat.log p n = 1 := by
  classical
  let color (i : ℕ) (p : S) : Fin (4*p.val) :=
    ⟨bin p (2^i),bin_lt (hS p p.property).one_lt⟩
  obtain ⟨B,hB⟩ := bounded_representative color
  refine ⟨2^(B+4),Nat.one_le_pow _ _ (by decide),2^(B+4),?_⟩
  intro X hx
  let j := Nat.log 2 X
  have xp : X ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(B+4)) hx).ne'
  have hj : B+4 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1<2) xp).mpr hx
  obtain ⟨i,hi,eq⟩ := hB j
  let t := 2^(j-i-3)
  have scale : (2:ℕ)^(j-i-1) = 4*t := by
    rw [show j-i-1 = 2+(j-i-3) by omega,pow_add]
    rfl
  refine ⟨t,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-i-3 ≤ j)).trans (Nat.pow_log_le_self _ xp)
  · have hlt : X < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1 ≤ B+4+(j-i-3))
    rw [pow_add 2 (B+4) (j-i-3)] at bound
    exact hlt.le.trans bound
  · intro n hnlo hnhi p hp
    exact equal_bins (hS p hp).one_lt (by omega) (congrArg Fin.val (congrFun eq ⟨p,hp⟩))
      n (by rw [scale]; omega) (by rw [scale]; omega)


end WindowProof

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1.H1 := by
  intro K
  classical
  let S := (Finset.Icc 1 K).filter Nat.Prime
  obtain ⟨D,hD,X₀,windows⟩ := WindowProof.multiplicative_windows S (fun p h => (Finset.mem_filter.mp h).2)
  refine ⟨D,hD,X₀,?_⟩
  intro X hx
  obtain ⟨t,ta,tb,win⟩ := windows X hx
  refine ⟨t,ta,tb,?_⟩
  intro n ha hb p hp hK
  exact win n ha hb p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hK⟩,hp⟩)
