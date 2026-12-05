import OMAStatements.S_oeis_a096135
import Mathlib

/-! STATUS: NEW. Every triangular row in Amarnath Murthy's A096135 has a positive
permutation whose decimal concatenation is divisible by its index. This settles
the positivity conjectures A096135 and A096136. Equal-width rows use a cyclic
translation chosen over the prime-power factors. For a mixed-width row, protect a
two-entry suffix and use two families of transpositions within the majority-width
interval. The second family spans a single entry of the other width.
Source: https://oeis.org/A096135
Written proof: https://github.com/Mapika/open-math-agents/blob/8039a71ff4d992b6e4b7388525803659814e7617/research/triangular-concatenations/mixed.md -/

namespace MurthyAlgebra
open Finset

def G {R : Type*} [CommSemiring R] (b : R) (n : ℕ) : R :=
  ∑ i ∈ range n, b^i

def W {R : Type*} [CommSemiring R] (b : R) (n : ℕ) : R :=
  ∑ i ∈ range n, (i:R)*b^i

private theorem G_add {R : Type*} [CommSemiring R] (b : R) (m n : ℕ) :
    G b (m+n) = G b m + b^m*G b n := by
  simp [G, sum_range_add, pow_add, mul_sum]

private theorem W_add {R : Type*} [CommSemiring R] (b : R) (m n : ℕ) :
    W b (m+n) = W b m + b^m*((m:R)*G b n+W b n) := by
  simp only [W, G, sum_range_add, pow_add, Nat.cast_add, mul_add, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  ring

private theorem geom_blocks {R : Type*} [CommSemiring R] (b : R) (p m : ℕ) :
    G b (p*m) = G b p * G (b^p) m ∧
    W b (p*m) = W b p * G (b^p) m + (p:R)*G b p * W (b^p) m := by
  induction m with
  | zero => simp [G,W]
  | succ m ih =>
    rw [Nat.mul_succ, G_add, W_add, ih.1, ih.2]
    simp only [G, W, sum_range_succ, Nat.cast_mul, ← pow_mul]
    constructor <;> ring

private theorem prime_block (p B : ℕ) (h : B ≡ 1 [MOD p]) (ho : Odd p) :
    p ∣ G B p ∧ p ∣ W B p := by
  have s : G B p ≡ ∑ _i ∈ range p, 1 [MOD p] :=
    Nat.ModEq.sum (fun i _ => by simpa using h.pow i)
  have w : W B p ≡ ∑ i ∈ range p, i [MOD p] :=
    Nat.ModEq.sum (fun i _ => by simpa using (h.pow i).mul_left i)
  constructor
  · apply Nat.modEq_zero_iff_dvd.mp
    exact (show G B p ≡ p [MOD p] by simpa using s).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  · apply Nat.modEq_zero_iff_dvd.mp
    apply w.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rcases ho with ⟨k,hk⟩
    rw [sum_range_id, show p-1=2*k by omega, ← Nat.mul_assoc, Nat.mul_right_comm p 2 k]
    simp

private theorem vanishes (p B n a : ℕ) (h : B ≡ 1 [MOD p]) (ho : Odd p)
    (hd : p^a ∣ n) : p^a ∣ G B n ∧ p^a ∣ W B n := by
  induction a generalizing B n with
  | zero => simp
  | succ a ih =>
    obtain ⟨k,rfl⟩ := hd
    rw [pow_succ',Nat.mul_assoc]
    obtain ⟨sg,sw⟩ := prime_block p B h ho
    obtain ⟨ig,iw⟩ := ih (B^p) (p^a*k) (by simpa using h.pow p) (dvd_mul_right ..)
    obtain ⟨g,w⟩ := geom_blocks B p (p^a*k)
    rw [g,w]
    exact ⟨Nat.mul_dvd_mul sg ig, dvd_add (Nat.mul_dvd_mul sw ig)
      (Nat.mul_dvd_mul (dvd_mul_right ..) iw)⟩

private theorem tel {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    (b-1)*W b n = (n:R)*b^n-b*G b n := by
  induction n with
  | zero => simp [G,W]
  | succ n ih =>
    have hg : G b (n+1) = G b n+b^n := sum_range_succ ..
    have hw : W b (n+1) = W b n+(n:R)*b^n := sum_range_succ ..
    rw [hg,hw,mul_add,ih,pow_succ,Nat.cast_succ]
    ring

@[simp] private theorem map_G {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : R) (n : ℕ) : f (G b n) = G (f b) n := by simp [G]
@[simp] private theorem map_W {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : R) (n : ℕ) : f (W b n) = W (f b) n := by simp [W]

private theorem at_prime (n B p a : ℕ) (hB : 0<B) (he : Even B)
    (hp : p.Prime) (hd : p^a ∣ n) :
    ∃ c : ZMod (p^a), W (B:ZMod (p^a)) n + c*G (B:ZMod (p^a)) n = 0 := by
  by_cases hb : p ∣ B-1
  · have hcon : B ≡ 1 [MOD p] := by
      obtain ⟨v,hv⟩ := hb
      rw [show B = p*v+1 by omega]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p v)).add_right 1
    have ho : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      rcases he with ⟨k,hk⟩
      obtain ⟨v,hv⟩ := hb
      omega)
    obtain ⟨hg,hw⟩ := vanishes p B n a hcon ho hd
    refine ⟨0,?_⟩
    simpa [W] using (ZMod.natCast_eq_zero_iff _ _).mpr hw
  · have hc : (B-1).Coprime (p^a) := (hp.coprime_iff_not_dvd.mpr hb).symm.pow_right _
    have hu : IsUnit ((B:ZMod (p^a))-1) := by
      simpa [Nat.cast_sub (show 1≤B by omega)] using (ZMod.isUnit_iff_coprime _ _).mpr hc
    obtain ⟨v,hv⟩ := hu
    refine ⟨↑(v⁻¹)*(B:ZMod (p^a)),?_⟩
    apply v.isUnit.mul_right_inj.mp
    rw [mul_zero,mul_add,show (v:ZMod (p^a))*W (B:ZMod (p^a)) n = _ from hv ▸ tel (B:ZMod (p^a)) n]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    simp [← mul_assoc]

/-- A single offset annihilates the positional sum of all residues in any positive even base. -/
theorem exists_offset (n B : ℕ) (hn : 0<n) (hB : 0<B) (he : Even B) :
    ∃ c : ℕ, n ∣ ∑ i ∈ range n, (i+c)*B^i := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let e := ZMod.equivPi n (by omega)
  have loc (p : n.primeFactors) := at_prime n B p (n.factorization p) hB he
    (Nat.prime_of_mem_primeFactors p.property) (Nat.ordProj_dvd ..)
  choose f own using loc
  let c := e.symm f
  have global : W (B:ZMod n) n + c * G (B:ZMod n) n = 0 := by
    apply e.injective
    ext p
    let proj := (Pi.evalRingHom _ p).comp e.toRingHom
    change proj (W (B:ZMod n) n + c * G (B:ZMod n) n) = proj 0
    have hc : proj c = f p := congrFun (e.apply_symm_apply f) p
    simpa only [map_add, map_mul, map_G, map_W, map_natCast, hc, map_zero] using
      (show W (B:ZMod _) n + f p*G (B:ZMod _) n = 0 from own p)
  refine ⟨c.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simpa [W,G,add_mul,sum_add_distrib,mul_sum] using global

end MurthyAlgebra

namespace MurthyRows
open scoped Fin.NatCast
open Finset OMA.S_oeis_a096135

private theorem fold_weight {n w : ℕ} (f : Fin n → ℕ)
    (hw : ∀ i, (Nat.digits 10 (f i)).length = w) (acc : ℕ) :
    ((List.ofFn f).reverse.foldl (fun a x : ℕ => a*10^(Nat.digits 10 x).length+x) acc) =
      acc*(10^w)^n + ∑ i, f i*(10^w)^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.reverse_cons,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,hw]
    rw [ih (fun i : Fin n => f i.succ) (fun i => hw _),Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
      ←Nat.mul_assoc,←Finset.sum_mul]
    ring

/-- An actual permutation of the source row whose concatenation is divisible by its index. -/
theorem equal_width (n w : ℕ) (hn : 0 < n)
    (hw : ∀ x ∈ rowNums n, (Nat.digits 10 x).length = w) :
    ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let A := tri (n-1)+1
  let f (i : Fin n) := A + i.val
  have list_eq : List.ofFn f = rowNums n := by
    apply List.ext_getElem
    · simp [rowNums]
    · intro i hl hr
      simp [rowNums,f,A]
  have inrow (i : Fin n) : f i ∈ rowNums n := by
    rw [←list_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have pos : 0 < w := by
    rw [←hw (f 0) (inrow 0),Nat.length_digits 10 (f 0) (by decide) (by simp [f,A])]
    omega
  let B := 10^w
  have eb : Even B := Even.pow_of_ne_zero (by decide : Even 10) (by omega)
  obtain ⟨c,hc⟩ := MurthyAlgebra.exists_offset n B hn (by dsimp [B]; positivity) eb
  let σ : Equiv.Perm (Fin n) := Equiv.addRight ((c : Fin n) - (A : Fin n))
  let g : Fin n → ℕ := f ∘ σ
  have congr (i : Fin n) : g i ≡ i.val+c [MOD n] := by
    have castEq : (g i : Fin n) = ((i.val+c : ℕ) : Fin n) := by
      simp [g,f,σ]
      abel
    have e := congrArg Fin.val castEq
    simpa only [Nat.ModEq,Fin.val_natCast] using e
  refine ⟨(List.ofFn g).reverse,(List.reverse_perm _).trans ?_,?_⟩
  · rw [←list_eq]
    exact σ.ofFn_comp_perm f
  · change n ∣ (List.ofFn g).reverse.foldl _ 0
    rw [fold_weight g (fun i => hw _ (inrow (σ i))) 0,zero_mul,zero_add]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (Nat.ModEq.sum (s:=univ) (fun i _ => (congr i).mul_right (B^i.val))).trans
    rw [Fin.sum_univ_eq_sum_range (fun i => (i+c)*B^i) n]
    exact Nat.modEq_zero_iff_dvd.mpr hc

end MurthyRows

open OMA.S_oeis_a096135
namespace MurthyRows

def HasOrdering (n : ℕ) : Prop :=
  ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l

private theorem zeroRow : row 0 = [] := by decide

theorem chosen_perm (n : ℕ) (h : HasOrdering n) : (row n).Perm (rowNums n) := by
  obtain ⟨l,hl,hd⟩ := h
  have hm : l ∈ candidates n := by simpa [candidates,List.mem_permutations'] using And.intro hl hd
  cases he : (candidates n).argmin concatNum with
  | none => simp [List.argmin_eq_none.mp he] at hm
  | some v =>
    have hv : v ∈ candidates n := List.argmin_mem (by simp [he] : v ∈ (candidates n).argmin concatNum)
    simpa [row,he] using List.mem_permutations'.mp (List.mem_filter.mp hv).1

theorem flatten_positive (H : ∀ n : ℕ, 0 < n → HasOrdering n) :
    type_of% @OMA.S_oeis_a096135.main := by
  intro k hk
  have perm (n : ℕ) : (row n).Perm (rowNums n) := by
    cases n with
    | zero => simp [zeroRow, rowNums]
    | succ n => exact chosen_perm _ (H _ (by omega))
  have lengths (n : ℕ) : (row n).length = n := by simpa [rowNums] using (perm n).length_eq
  have hbound : k-1 < ((List.range (k+1)).flatMap row).length := by
    rw [List.range_succ, List.flatMap_append]
    simp [lengths]
    omega
  rw [a, List.getD_eq_getElem _ _ hbound]
  intro hz
  have hm := List.getElem_mem hbound
  rw [hz] at hm
  obtain ⟨n,_,hn⟩ := List.mem_flatMap.1 hm
  obtain ⟨i,_,hi⟩ := List.mem_range'.1 ((perm n).mem_iff.mp hn)
  omega
end MurthyRows

namespace MurthyRows
open scoped Fin.NatCast
open OMA.S_oeis_a096135

private theorem residue_in_interval (lo len a b : ℕ) (ha : 0<a) (h : a≤len) (_hb : b<a) :
    ∃ z ∈ List.range' lo len, z ≡ b [MOD a] := by
  let _ : NeZero a := ⟨by omega⟩
  let j : Fin a := (b : Fin a) - (lo : Fin a)
  refine ⟨lo+j.val,List.mem_range'.mpr ⟨j.val,j.isLt.trans_le h,by simp⟩,?_⟩
  have eq : ((lo+j.val : ℕ) : Fin a) = (b : Fin a) := by simp [j]
  simpa only [Nat.ModEq,Fin.val_natCast] using congrArg Fin.val eq

/-- In any interval of at least a consecutive integers choose two distinct entries
giving the required residues for the last and penultimate positions. -/
theorem suffix_entries (lo len a p : ℕ) (ha : 0<a) (hp : 1<p) (dv : p ∣ a) (h : a≤len) :
    ∃ z ∈ List.range' lo len, ∃ y ∈ List.range' lo len, y≠z ∧ a ∣ z ∧ a/p ∣ y := by
  have pa := Nat.le_of_dvd ha dv
  have pd : 0 < a/p := Nat.div_pos pa (by omega)
  have lt : a/p < a := Nat.div_lt_self ha hp
  obtain ⟨z,hz,ez⟩ := residue_in_interval lo len a 0 ha h ha
  obtain ⟨y,hy,ey⟩ := residue_in_interval lo len a (a/p) ha h lt
  have ydv : a/p ∣ y := by
    have ymod := ey.of_dvd (Nat.div_dvd_of_dvd dv)
    exact Nat.modEq_zero_iff_dvd.mp (ymod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  refine ⟨z,hz,y,hy,?_,Nat.modEq_zero_iff_dvd.mp ez,ydv⟩
  intro eq
  have bad := ey.symm.trans (eq ▸ ez)
  have impossible := Nat.modEq_zero_iff_dvd.mp bad
  exact (not_le.mpr lt) (Nat.le_of_dvd pd impossible)

private theorem exp_bound (j : ℕ) : 2*10^(j+2) ≤ 16^(j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+2=(j+2)+1 by omega,pow_succ 10 (j+2),pow_succ 16 (j+2)]
    omega

/-- Each row entry contains enough decimal digits to erase the full 2,5-part
of the row modulus after two suffix entries. -/
theorem width_bound {n x : ℕ} (hx : x ∈ rowNums n) : n ≤ 4^(Nat.digits 10 x).length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ j =>
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hx
    simp [tri] at eq
    let w := (Nat.digits 10 x).length
    have xb : x < 10^w := Nat.lt_base_pow_length_digits (by decide : 1<10)
    have prod : j*(j+1) < 2*x := by omega
    have pos : 0<w := by
      dsimp [w]; rw [Nat.length_digits 10 x (by decide) (by omega)]; omega
    change j+1 ≤ 4^w
    by_cases small : w=1
    · rw [small,pow_one]
      rw [small,pow_one] at xb
      by_contra! bad
      have := Nat.mul_le_mul (show 4≤j by omega) (show 5≤j+1 by omega)
      omega
    · obtain ⟨d,ed⟩ : ∃ d, w=d+2 := ⟨w-2,by omega⟩
      have limit : 2*10^w ≤ 4^w*4^w := by
        rw [←Nat.mul_pow,ed]; exact exp_bound _
      by_contra! bad
      have cmp := Nat.mul_le_mul (show 4^w≤j by omega) (show 4^w≤j+1 by omega)
      omega

private theorem divisor_digits {α β n y z : ℕ} (hn : 2^α*5^β ∣ n) (npos : 0<n)
    (hy : y ∈ rowNums n) (hz : z ∈ rowNums n) :
    2^α*5^β ∣ 10^((Nat.digits 10 y).length+(Nat.digits 10 z).length) := by
  let w := min (Nat.digits 10 y).length (Nat.digits 10 z).length
  have nw : n ≤ 4^w := by
    rcases le_total (Nat.digits 10 y).length (Nat.digits 10 z).length with h|h
    · simpa [w,min_eq_left h] using width_bound hy
    · simpa [w,min_eq_right h] using width_bound hz
  have num : 2^α*5^β ≤ n := Nat.le_of_dvd npos hn
  have pw : 4^w=2^(2*w) := by rw [pow_mul]; rfl
  rw [pw] at nw
  have ea : α ≤ 2*w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (num.trans nw))
  have eb : β ≤ 2*w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤5) _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (num.trans nw)))
  have yw : w ≤ (Nat.digits 10 y).length := min_le_left _ _
  have zw : w ≤ (Nat.digits 10 z).length := min_le_right _ _
  have ha : α ≤ (Nat.digits 10 y).length + (Nat.digits 10 z).length := by omega
  have hb : β ≤ (Nat.digits 10 y).length + (Nat.digits 10 z).length := by omega
  exact (mul_pow 2 5 _).symm ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow _ ha) (Nat.pow_dvd_pow _ hb)

/-- The two prescribed final values kill the full 2,5-part, for every prefix. -/
theorem suffix_divides {n α β p y z : ℕ} (hn : 0<n) (component : 2^α*5^β ∣ n)
    (hp : p ∣ 10) (pa : p ∣ 2^α*5^β) (hy : y ∈ rowNums n) (hz : z ∈ rowNums n)
    (yd : (2^α*5^β)/p ∣ y) (zd : 2^α*5^β ∣ z) (l : List ℕ) :
    2^α*5^β ∣ concatNum (l ++ [y,z]) := by
  have yz := divisor_digits component hn hy hz
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hz
  have wpos : 0 < (Nat.digits 10 z).length := by
    rw [Nat.length_digits 10 z (by decide) (by omega)]; omega
  have az : p ∣ 10^(Nat.digits 10 z).length := hp.trans (dvd_pow_self 10 (by omega))
  have yd' := Nat.mul_dvd_mul yd az
  rw [Nat.div_mul_cancel pa] at yd'
  unfold concatNum
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [Nat.add_mul,Nat.mul_assoc,←pow_add]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right yz _) yd') zd

/-- Every row indexed by a positive 2,5-smooth integer has a divisible ordering,
including those meeting a power of ten. -/
theorem smooth_row {n : ℕ} (α β : ℕ) (idx : n = 2^α*5^β) :
    ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l := by
  by_cases one : n=1
  · exact ⟨rowNums n,List.Perm.refl _,one ▸ one_dvd _⟩
  have hn : 0<n := by rw [idx]; positivity
  obtain ⟨p,hp,div,ten⟩ : ∃ p : ℕ, 1<p ∧ p∣n ∧ p∣10 := by
    by_cases small : α=0
    · have big : β≠0 := by rintro rfl; simp_all
      exact ⟨5,by decide,by simp [idx,small,big],by decide⟩
    · exact ⟨2,by decide,by rw [idx]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 small) _,by decide⟩
  obtain ⟨z,hz,y,hy,ne,dz,dy⟩ := suffix_entries (tri (n-1)+1) n n p hn hp div (le_refl _)
  change z ∈ rowNums n at hz
  change y ∈ rowNums n at hy
  let r := ((rowNums n).erase z).erase y
  have hy' : y ∈ (rowNums n).erase z := (List.mem_erase_of_ne ne).2 hy
  have perm : (z :: y :: r).Perm (rowNums n) :=
    ((List.perm_cons_erase hy').symm.cons z).trans (List.perm_cons_erase hz).symm
  refine ⟨r.reverse ++ [y,z],?_,?_⟩
  · simpa using (List.reverse_perm (z::y::r)).trans perm
  · have h := suffix_divides (n:=n) (α:=α) (β:=β) hn (by rw [←idx]) ten (idx ▸ div) hy hz
      (idx ▸ dy) (idx ▸ dz) r.reverse
    simpa only [←idx] using h

end MurthyRows

open OMA.S_oeis_a096135
namespace MurthyRows

private def start (n : ℕ) := tri (n-1)+1
private def last (n : ℕ) := start n + n - 1

private theorem uniform_ends (n : ℕ) (hn : 0 < n)
    (h : Nat.log 10 (start n) = Nat.log 10 (last n)) : HasOrdering n := by
  apply equal_width n (Nat.log 10 (start n)+1) hn
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
  have lo : start n ≤ tri (n-1)+1+1*i := by simp [start]
  have up : tri (n-1)+1+1*i ≤ last n := by dsimp [last,start]; omega
  rw [Nat.length_digits _ _ (by decide) (by omega)]
  have l := Nat.log_mono_right (b:=10) lo
  have u := Nat.log_mono_right (b:=10) up
  omega

private theorem small_range : ∀ k : Fin 1024, let n := k.val
    Nat.log 10 (start n) = Nat.log 10 (last n) ∨ n=4 ∨ n=14 ∨ n=45 ∨ n=141 ∨ n=447 := by
  decide +kernel

private def exchange (n j : ℕ) := (List.range n).map (fun i =>
  start n + (if i=0 then j else if i=j then 0 else i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_special (n : ℕ) (hs : n=4 ∨ n=14 ∨ n=45 ∨ n=141 ∨ n=447) :
    HasOrdering n := by
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[7,9,10,8],by decide +kernel,by decide +kernel⟩
  · exact ⟨[95,97,100,101,104,105,102,92,94,103,93,99,96,98],by decide +kernel,by decide +kernel⟩
  · exact ⟨rowNums 45,List.Perm.refl _,by decide +kernel⟩
  · exact ⟨exchange 141 4,by decide +kernel,by decide +kernel⟩
  · exact ⟨exchange 447 8,by decide +kernel,by decide +kernel⟩

theorem small_rows (n : ℕ) (hn : 0 < n) (hsmall : n<1024) : HasOrdering n := by
  rcases small_range ⟨n,hsmall⟩ with h | h
  · exact uniform_ends n hn h
  · exact small_special n h
end MurthyRows

open OMA.S_oeis_a096135
namespace MurthyGeometry

private theorem width_at {x k : ℕ} (l : 10^k ≤ x) (u : x < 10^(k+1)) :
    (Nat.digits 10 x).length=k+1 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) l
  rw [Nat.length_digits _ _ (by decide) hx.ne']
  have := Nat.le_log_of_pow_le (by decide) l
  have := Nat.log_lt_of_lt_pow hx.ne' u
  omega

/-- A majority interval and an actual unused-width separator in every mixed row. -/
theorem majority {n : ℕ} (hn : 0<n)
    (hm : ¬∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length=w) :
    ∃ lo len d e sep : ℕ, n ≤ 2*len ∧ (d=e+1 ∨ e=d+1) ∧
      sep ∈ rowNums n ∧ (Nat.digits 10 sep).length=e ∧
      ∀ x, lo≤x → x<lo+len → x ∈ rowNums n ∧ (Nat.digits 10 x).length=d := by
  let a := tri (n-1)+1
  have ap : 0<a := by dsimp [a]; omega
  have na : n ≤ a := by
    cases n with
    | zero => omega
    | succ k =>
      change k+1 ≤ k*(k+1)/2+1
      rcases k with _|k
      · decide
      · have h : 2*(k+1) ≤ (k+1)*(k+1+1) := by nlinarith
        omega
  have mem (x : ℕ) : x ∈ rowNums n ↔ a ≤ x ∧ x < a+n := by
    simp only [rowNums,List.mem_range',one_mul]
    change (∃ i<n, x=a+i) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h; exact ⟨x-a,by omega,by omega⟩
  let k := Nat.log 10 a
  let b := 10^(k+1)
  have bot : 10^k ≤ a := Nat.pow_log_le_self _ ap.ne'
  have ab : a<b := Nat.lt_pow_succ_log_self (by decide) a
  have bup : b < a+n := by
    by_contra! stop
    apply hm
    refine ⟨k+1,?_⟩
    intro x hx
    obtain ⟨xl,xu⟩ := (mem x).1 hx
    exact width_at (bot.trans xl) (xu.trans_le stop)
  have top : a+n ≤ 10^((k+1)+1) := by
    change a+n ≤ b*10
    omega
  have lower (x : ℕ) (l:a≤x) (u:x<b) := width_at (bot.trans l) u
  have upper (x : ℕ) (l:b≤x) (u:x<a+n) := width_at l (u.trans_le top)
  by_cases more : n ≤ 2*(b-a)
  · refine ⟨a,b-a,k+1,k+1+1,b,more,Or.inr rfl,(mem _).2 ⟨ab.le,bup⟩,upper b le_rfl bup,?_⟩
    intro x l u
    exact ⟨(mem _).2 ⟨l,by omega⟩,lower x l (by omega)⟩
  · refine ⟨b,a+n-b,k+1+1,k+1,a,by omega,Or.inl rfl,(mem _).2 ⟨le_rfl,by omega⟩,lower a le_rfl ab,?_⟩
    intro x l u
    exact ⟨(mem _).2 ⟨by omega,by omega⟩,upper x l (by omega)⟩
end MurthyGeometry

namespace MurthyCoeff

theorem split_index (n : ℕ) (hn : 0 < n) :
    ∃ α β u : ℕ, n = (2^α * 5^β)*u ∧ 0<u ∧ Nat.Coprime 10 u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : 2∣n
    · have p : 0 < n/2 := Nat.div_pos (Nat.le_of_dvd hn e) (by decide)
      obtain ⟨α,β,u,eq,hu,cp⟩ := ih (n/2) (Nat.div_lt_self hn (by decide)) p
      refine ⟨α+1,β,u,?_,hu,cp⟩
      calc n = 2*(n/2) := (Nat.mul_div_cancel' e).symm
           _ = _ := by rw [eq,pow_succ]; ring
    by_cases f : 5∣n
    · have p : 0 < n/5 := Nat.div_pos (Nat.le_of_dvd hn f) (by decide)
      obtain ⟨α,β,u,eq,hu,cp⟩ := ih (n/5) (Nat.div_lt_self hn (by decide)) p
      refine ⟨α,β+1,u,?_,hu,cp⟩
      calc n = 5*(n/5) := (Nat.mul_div_cancel' f).symm
           _ = _ := by rw [eq,pow_succ]; ring
    refine ⟨0,0,n,by simp,hn,?_⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr e).mul_left
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr f)

theorem split_coprime {u : ℕ} (hu : Nat.Coprime 10 u) (α β : ℕ) :
    Nat.Coprime (2^α*5^β) u :=
  ((hu.of_dvd_left (by decide : 2∣10)).pow_left α).mul_left
    ((hu.of_dvd_left (by decide : 5∣10)).pow_left β)

end MurthyCoeff

open OMA.S_oeis_a096135
namespace MurthyGeometry

theorem prepare {n : ℕ} (hn : 1024≤n)
    (hm : ¬∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length=w)
    (ns : ¬∃ α β : ℕ, n=2^α*5^β) :
    ∃ u a lo len d e sep y z : ℕ,
      n=a*u ∧ a.Coprime u ∧ 1<u ∧ Nat.Coprime 10 u ∧ n≤2*len ∧
      (d=e+1 ∨ e=d+1) ∧ sep∈rowNums n ∧ (Nat.digits 10 sep).length=e ∧
      y∈rowNums n ∧ z∈rowNums n ∧ (Nat.digits 10 y).length=d ∧
      (Nat.digits 10 z).length=d ∧ y≠z ∧ sep≠y ∧ sep≠z ∧
      (∀ x, lo≤x → x<lo+len → x∈rowNums n ∧ (Nat.digits 10 x).length=d) ∧
      (∀ l : List ℕ, a∣concatNum (l++[y,z])) := by
  obtain ⟨lo,len,d,e,sep,hmaj,de,hs,es,I⟩ := majority (by omega) hm
  obtain ⟨α,β,u,idx,hup,hu⟩ := MurthyCoeff.split_index n (by omega)
  let a := 2^α*5^β
  have ap : 0<a := by dsimp [a]; positivity
  have big : 1<u := by
    by_contra! h
    have eu : u=1 := by omega
    exact ns ⟨α,β,by simpa [eu] using idx⟩
  have length : a≤len := by
    have mul : a*2 ≤ a*u := Nat.mul_le_mul_left a big
    change n=a*u at idx
    omega
  have tail : ∃ y z, (lo≤y ∧ y<lo+len) ∧ (lo≤z ∧ z<lo+len) ∧
      y≠z ∧ ∀ l : List ℕ, a∣concatNum (l++[y,z]) := by
    by_cases az : a=1
    · exact ⟨lo,lo+1,⟨le_rfl,by omega⟩,⟨by omega,by omega⟩,by omega,by simp [az]⟩
    obtain ⟨p,pp,pa,pt⟩ : ∃ p : ℕ, 1<p ∧ p∣a ∧ p∣10 := by
      by_cases ha : α=0
      · have hb : β≠0 := by rintro rfl; simp [a,ha] at az
        exact ⟨5,by decide,by simp [a,ha,hb],by decide⟩
      · exact ⟨2,by decide,dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _,by decide⟩
    obtain ⟨z,hz,y,hy,hne,zd,yd⟩ := MurthyRows.suffix_entries lo len a p ap pp pa length
    have inside {s} (h:s∈List.range' lo len) : lo ≤ s ∧ s < lo+len := by
      obtain ⟨i,hi,rfl⟩ := List.mem_range'.1 h
      omega
    have hy' := inside hy
    have hz' := inside hz
    refine ⟨y,z,hy',hz',hne,?_⟩
    exact MurthyRows.suffix_divides (α:=α) (β:=β) (by omega : 0<n) ⟨u,idx⟩ pt pa
      (I y hy'.1 hy'.2).1 (I z hz'.1 hz'.2).1 yd zd
  obtain ⟨y,z,hy,hz,ne,hend⟩ := tail
  obtain ⟨ys,yd⟩ := I y hy.1 hy.2
  obtain ⟨zs,zd⟩ := I z hz.1 hz.2
  have dis : d≠e := by omega
  refine ⟨u,a,lo,len,d,e,sep,y,z,idx,MurthyCoeff.split_coprime hu _ _,big,hu,hmaj,
    de,hs,es,ys,zs,yd,zd,ne,?_,?_,I,hend⟩
  · rintro rfl; omega
  · rintro rfl; omega
end MurthyGeometry

namespace MurthyFinish
open OMA.S_oeis_a096135

theorem from_layout (layout : ∀ {n u lo len d e z y x : ℕ} (_hn : 1024 ≤ n) (_upos : 0 < u)
    (_un : u ∣ n) (_cop : Nat.Coprime 10 u) (_major : n ≤ 2*len)
    (_neigh : e=d+1 ∨ d=e+1)
    (_interval : ∀ a, lo≤a → a<lo+len → a ∈ rowNums n ∧ (Nat.digits 10 a).length=d)
    (_zmem : z ∈ rowNums n) (_ymem : y ∈ rowNums n) (_xmem : x ∈ rowNums n)
    (_hwz : (Nat.digits 10 z).length=e) (_hwy : (Nat.digits 10 y).length=d)
    (_hwx : (Nat.digits 10 x).length=d) (_nod : [z,y,x].Nodup),
    ∃ l : List ℕ, (l++[y,x]).Perm (rowNums n) ∧ u ∣ concatNum (l++[y,x])) : type_of% @OMA.S_oeis_a096135.main := by
  apply MurthyRows.flatten_positive
  intro n hn
  by_cases sm : n < 1024
  · exact MurthyRows.small_rows n hn sm
  by_cases ns : ∃ α β : ℕ, n=2^α*5^β
  · obtain ⟨α,β,eq⟩ := ns
    exact MurthyRows.smooth_row α β eq
  by_cases un : ∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length=w
  · obtain ⟨w,hw⟩ := un
    exact MurthyRows.equal_width n w hn hw
  obtain ⟨u,a,lo,len,d,e,sep,y,z,eq,cop,big,dec,major,neigh,hs,es,hy,hz,ey,ez,ne,ny,nz,I,tail⟩ :=
    MurthyGeometry.prepare (by omega : 1024≤n) un ns
  obtain ⟨l,perm,du⟩ := layout (by omega : 1024≤n) (by omega : 0<u)
    (eq ▸ dvd_mul_left u a) dec major neigh.symm I hs hy hz es ey ez
    (by simp [ne,ny,nz])
  refine ⟨l++[y,z],perm,?_⟩
  rw [eq]
  exact cop.mul_dvd_of_dvd_of_dvd (tail l) du
end MurthyFinish

namespace MurthySwitch
open Finset

/-- Two translates of genuinely more than half a finite group must intersect. -/
private theorem dense_sum {m q : ℕ} [NeZero m] (rq : m < 2*q)
    (v : Fin q → ZMod m) (inj : Function.Injective v) (u₁ u₂ : (ZMod m)ˣ) (t : ZMod m) :
    ∃ i j, (u₁ : ZMod m)*v i + (u₂ : ZMod m)*v j = t := by
  classical
  let f (i : Fin q) := (u₁ : ZMod m)*v i
  let g (i : Fin q) := t-(u₂ : ZMod m)*v i
  have hf : Function.Injective f := fun _ _ e => inj (u₁.mul_right_inj.mp e)
  have hg : Function.Injective g := by
    intro i j h
    exact inj (u₂.mul_right_inj.mp (sub_right_inj.mp h))
  let A := univ.image f
  let B := univ.image g
  have ha : A.card = q := by simp [A,card_image_of_injective _ hf]
  have hb : B.card = q := by simp [B,card_image_of_injective _ hg]
  have eq := card_union_add_card_inter A B
  have cap : (A∪B).card ≤ m := by simpa only [ZMod.card] using card_le_univ (A∪B)
  have hh : 0 < (A∩B).card := by omega
  obtain ⟨a,ia⟩ := card_pos.mp hh
  obtain ⟨i,-,ei⟩ := mem_image.mp (mem_inter.mp ia).1
  obtain ⟨j,-,ej⟩ := mem_image.mp (mem_inter.mp ia).2
  refine ⟨i,j,?_⟩
  exact eq_sub_iff_add_eq.mp (ei.trans ej.symm)

private theorem possible_difference (lo len d : ℕ) (S : Finset ℕ)
    (room : d + 2*S.card < len) :
    ∃ x : ℕ, lo ≤ x ∧ x+d < lo+len ∧ x ∉ S ∧ x+d ∉ S := by
  let B := S ∪ S.image (fun z => z-d)
  let A := Ico lo (lo+(len-d))
  have ha : A.card=len-d := by simp [A]
  have hb : B.card ≤ 2*S.card := by
    exact (card_union_le ..).trans (by have h := card_image_le (s:=S) (f:=fun z => z-d); omega)
  have ex : ∃ x ∈ A, x ∉ B := by
    by_contra! bad
    have := card_le_card (show A ⊆ B from bad)
    omega
  obtain ⟨x,hx,out⟩ := ex
  have lr := mem_Ico.mp hx
  refine ⟨x,lr.1,by omega,fun xS => out (mem_union_left _ xS),?_⟩
  intro xyS
  apply out <| mem_union_right _ <| mem_image.mpr ⟨x+d,xyS,?_⟩
  omega

private def val (m D : ℕ) (i : Fin (2*D)) : ℕ :=
  if i.val<D then i.val+1 else m-(i.val-D+1)

private theorem val_lt {m D : ℕ} (hD : 2*D < m) (i : Fin (2*D)) : val m D i < m := by
  have := i.isLt
  unfold val
  split <;> omega

private theorem distinct {m D : ℕ} (hD : 2*D < m) :
    Function.Injective (fun i : Fin (2*D) => (val m D i : ZMod m)) := by
  intro i j eq
  have e := congrArg ZMod.val eq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (val_lt hD _)] at e
  have ii := i.isLt
  have jj := j.isLt
  apply Fin.ext
  unfold val at e
  split at e <;> split at e <;> omega

private theorem realize {m D : ℕ} (hD : 2*D < m)
    (lo len : ℕ) (S : Finset ℕ) (room : D+2*S.card < len) (i : Fin (2*D)) :
    ∃ a b : ℕ, a≠b ∧ (lo≤a ∧ a<lo+len ∧ a ∉ S) ∧
      (lo≤b ∧ b<lo+len ∧ b ∉ S) ∧ (a : ZMod m)-b = val m D i := by
  have ii := i.isLt
  by_cases lt : i.val<D
  · obtain ⟨x,xl,xu,xo,yo⟩ := possible_difference lo len (i.val+1) S (by omega)
    refine ⟨x+(i.val+1),x,by omega,⟨by omega,xu,yo⟩,⟨xl,by omega,xo⟩,?_⟩
    simp [val,lt]
  · let d := i.val-D+1
    have dp : 0<d := by dsimp [d]; omega
    have dd : d≤D := by dsimp [d]; omega
    obtain ⟨x,xl,xu,xo,yo⟩ := possible_difference lo len d S (by omega)
    refine ⟨x,x+d,by omega,⟨xl,by omega,xo⟩,⟨by omega,xu,yo⟩,?_⟩
    simp [val,lt, Nat.cast_sub (by omega : d ≤ m),d]

/-- Prescribe any desired two-pair swap increment with four distinct
available entries from one sufficiently long interval. -/
theorem prescribe {n m lo len : ℕ} [NeZero m] (hn : 1024≤n) (hm : 1 < m)
    (odd : Odd m) (mn : m≤n) (major : n≤2*len) (S : Finset ℕ)
    (budget : 16*(S.card+2)≤n) (u₁ u₂ : (ZMod m)ˣ) (target : ZMod m) :
    ∃ a b c d : ℕ, [a,b,c,d].Nodup ∧
      (∀ x ∈ [a,b,c,d], lo≤x ∧ x<lo+len ∧ x ∉ S) ∧
      (u₁ : ZMod m)*((a : ZMod m)-b) + (u₂ : ZMod m)*((c : ZMod m)-d) = target := by
  let D := min (n/3) (m/2)
  obtain ⟨k,hk⟩ := odd
  have low : 2*D < m := by dsimp [D]; omega
  have high : m < 2*(2*D) := by dsimp [D]; omega
  obtain ⟨i,j,eq⟩ := dense_sum high (fun i => (val m D i : ZMod m)) (distinct low) u₁ u₂ target
  have room : D+2*(S.card+2) < len := by dsimp [D]; omega
  obtain ⟨a,b,ab,ao,bo,abv⟩ := realize low lo len S (by omega) i
  let U := insert a (insert b S)
  have card : U.card ≤ S.card+2 :=
    (card_insert_le ..).trans (by have := card_insert_le b S; omega)
  obtain ⟨c,d,cd,co,do',cdv⟩ := realize low lo len U (by omega) j
  have hc : c≠a ∧ c≠b ∧ c∉S := by simpa [U] using co.2.2
  have hd : d≠a ∧ d≠b ∧ d∉S := by simpa [U] using do'.2.2
  refine ⟨a,b,c,d,by simp [ab,cd,hc.1.symm,hc.2.1.symm,hd.1.symm,hd.2.1.symm],?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ao
    · exact bo
    · exact ⟨co.1,co.2.1,hc.2.2⟩
    · exact ⟨do'.1,do'.2.1,hd.2.2⟩
  · simpa only [abv,cdv] using eq

end MurthySwitch

namespace MurthySwitch

/-- Choose all blocks without repeats, preserving individual block conditions. -/
theorem choose_blocks {n lo len k : ℕ} (P : Fin k → (Fin 4 → ℕ) → Prop)
    (one : ∀ i S, 16 * (Finset.card S + 2) ≤ n →
      ∃ v : Fin 4 → ℕ, Function.Injective v ∧
        (∀ j, lo ≤ v j ∧ v j < lo+len ∧ v j ∉ S) ∧ P i v)
    (S : Finset ℕ) (room : 16*(S.card+4*k)≤n) :
    ∃ v : Fin k → Fin 4 → ℕ, Function.Injective (fun z : Fin k × Fin 4 => v z.1 z.2) ∧
      (∀ i j, lo ≤ v i j ∧ v i j < lo+len ∧ v i j ∉ S) ∧ ∀ i, P i (v i) := by
  classical
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0,fun ⟨i,_⟩ => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨w,winj,hw,pw⟩ := one 0 S (by omega)
    let T := Finset.univ.image w
    have tc : T.card ≤ 4 := by simpa [T] using (Finset.card_image_le (s:=Finset.univ) (f:=w))
    have tc' := Finset.card_union_le S T
    obtain ⟨v,inj,hv,pv⟩ := ih (fun i => P i.succ) (fun i => one i.succ) (S∪T) (by omega)
    refine ⟨Fin.cons w v,?_,?_,?_⟩
    · rintro ⟨i,j⟩ ⟨i',j'⟩ h
      change Fin.cons (α:=fun _ => Fin 4 → ℕ) w v i j = Fin.cons (α:=fun _ => Fin 4 → ℕ) w v i' j' at h
      induction i using Fin.cases <;> induction i' using Fin.cases
      · simp_all [winj.eq_iff]
      · rename_i b
        have := (hv b j').2.2
        simp_all [T]
      · rename_i a
        have := (hv a j).2.2
        simp_all [T]
      · rename_i a b
        exact congrArg (fun z : Fin k × Fin 4 => (z.1.succ,z.2)) (@inj (a,j) (b,j') h)
    · intro i j
      refine Fin.cases (hw j) (fun a => ?_) i
      obtain ⟨lb,ub,hS⟩ := hv a j
      exact ⟨lb,ub,fun hs => hS (Finset.mem_union_left _ hs)⟩
    · exact Fin.cases pw pv

theorem batch {n lo len k : ℕ} (m : Fin k → ℕ) [∀ i : Fin k, NeZero (m i)]
    (hn : 1024≤n) (hm : ∀ i : Fin k, 1 < m i) (odd : ∀ i : Fin k, Odd (m i)) (mn : ∀ i : Fin k, m i ≤ n)
    (major : n≤2*len) (S : Finset ℕ) (room : 16*(S.card+4*k)≤n)
    (u₁ u₂ : ∀ i, (ZMod (m i))ˣ) (target : ∀ i, ZMod (m i)) :
    ∃ v : Fin k → Fin 4 → ℕ, Function.Injective (fun z : Fin k × Fin 4 => v z.1 z.2) ∧
      (∀ i j, lo ≤ v i j ∧ v i j < lo+len ∧ v i j ∉ S) ∧
      ∀ i, (u₁ i : ZMod (m i))*((v i 0 : ZMod (m i))-v i 1) +
        (u₂ i : ZMod (m i))*((v i 2 : ZMod (m i))-v i 3) = target i := by
  refine choose_blocks (lo:=lo) (len:=len) (fun i w => (u₁ i : ZMod (m i))*((w 0 : ZMod (m i))-w 1) + (u₂ i : ZMod (m i))*((w 2 : ZMod (m i))-w 3) = target i) ?_ S room
  intro i U cap
  obtain ⟨a,b,c,d,hnod,hmem,eq⟩ :=
    prescribe (lo:=lo) hn (hm i) (odd i) (mn i) major U cap (u₁ i) (u₂ i) (target i)
  let w : Fin 4 → ℕ := [a,b,c,d].get
  refine ⟨w, List.nodup_iff_injective_get.mp hnod,fun j => hmem _ (List.get_mem ..),eq⟩

end MurthySwitch

namespace MurthyLayout
open OMA.S_oeis_a096135

abbrev Block := Fin 4 → ℕ
def chunks {k : ℕ} (f : Fin k → List ℕ) : List ℕ := ((List.ofFn f).reverse).flatten

def adjacent (w : Block) (b : Bool) : List ℕ :=
  if b then [w 0,w 1,w 2,w 3] else [w 1,w 0,w 3,w 2]
def leftPart (w : Block) (b : Bool) : List ℕ :=
  if b then [w 0,w 2] else [w 1,w 3]
def rightPart (w : Block) (b : Bool) : List ℕ :=
  if b then [w 1,w 3] else [w 0,w 2]

def script {k t : ℕ} (v : Fin k → Block) (w : Fin t → Block) (i : Fin k → Bool)
    (j : Fin t → Bool) (z y x : ℕ) : List ℕ :=
  chunks (fun a => adjacent (v a) (i a)) ++ chunks (fun a => leftPart (w a) (j a)) ++
  [z] ++ chunks (fun a => rightPart (w a) (j a)) ++ [y,x]

private theorem count_chunks {k : ℕ} (f : Fin k → List ℕ) (a : ℕ) :
    (chunks f).count a = ∑ i, (f i).count a := by
  induction k with
  | zero => simp [chunks]
  | succ k ih =>
    simp only [chunks,List.ofFn_succ,List.reverse_cons,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.count_append,Fin.sum_univ_succ]
    rw [←ih]; exact Nat.add_comm ..

def canon {k : ℕ} (v : Fin k → Block) := chunks (fun i => List.ofFn (v i))

theorem script_perm {k t : ℕ} (v : Fin k → Block) (w : Fin t → Block) (i : Fin k → Bool)
    (j : Fin t → Bool) (z y x : ℕ) :
    (script v w i j z y x).Perm (canon v ++ canon w ++ [z,y,x]) := by
  apply List.perm_iff_count.mpr
  intro a
  have four (f : Block) : List.ofFn f = [f 0,f 1,f 2,f 3] := rfl
  have ha (p : Fin k) : (adjacent (v p) (i p)).count a = (List.ofFn (v p)).count a := by
    cases h : i p <;> simp only [adjacent, Bool.false_eq_true, if_false, if_true, four, List.count_cons, List.count_nil] <;> omega
  have hc (p : Fin t) : (leftPart (w p) (j p)).count a + (rightPart (w p) (j p)).count a =
      (List.ofFn (w p)).count a := by
    cases h : j p <;> simp only [leftPart,rightPart, Bool.false_eq_true, if_false, if_true,four,List.count_cons,List.count_nil] <;> omega
  simp only [script,canon,List.count_append,count_chunks,ha,←hc,Finset.sum_add_distrib,
    List.count_cons,List.count_nil]
  omega

theorem mem_canon {k : ℕ} {v : Fin k → Block} {x : ℕ} :
    x ∈ canon v ↔ ∃ i j, v i j = x := by
  constructor
  · intro hx
    obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hl)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx
    exact ⟨i,j,hj⟩
  · rintro ⟨i,j,rfl⟩
    exact List.mem_flatten.mpr ⟨List.ofFn (v i),List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),
      List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem canon_nodup {k : ℕ} (v : Fin k → Block)
    (inj : Function.Injective (fun z : Fin k × Fin 4 => v z.1 z.2)) : (canon v).Nodup := by
  induction k with
  | zero => simp [canon,chunks]
  | succ k ih =>
    let tail (i : Fin k) := v i.succ
    have subinj : Function.Injective (fun z : Fin k × Fin 4 => tail z.1 z.2) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ h
      have h' := @inj (i.succ,j) (i'.succ,j') h
      simpa using h'
    have hn := ih tail subinj
    have eq : canon v = canon tail ++ List.ofFn (v 0) := by
      simp [canon,chunks,tail]
    rw [eq,List.nodup_append]
    refine ⟨hn,List.nodup_ofFn.mpr (fun a b h => congrArg Prod.snd (@inj (0,a) (0,b) h)),?_⟩
    rintro a ha b hb rfl
    obtain ⟨i,j,rfl⟩ := mem_canon.mp ha
    obtain ⟨l,hl⟩ := List.mem_ofFn.mp hb
    have := congrArg Prod.fst (@inj (0,l) (i.succ,j) hl)
    exact Fin.succ_ne_zero i this.symm

theorem fill {row prescribed : List ℕ} (hn : prescribed.Nodup) (h : prescribed ⊆ row) :
    ∃ pre : List ℕ, (pre ++ prescribed).Perm row := by
  obtain ⟨other,perm,sub⟩ := List.subperm_iff.mp (hn.subperm h)
  obtain ⟨rest,hr⟩ := sub.exists_perm_append
  exact ⟨rest,List.perm_append_comm.trans (hr.symm.trans perm)⟩

end MurthyLayout

namespace MurthyLayout
open OMA.S_oeis_a096135

def eval (l : List ℕ) (a : ℤ) : ℤ :=
  l.foldl (fun r x => r*10^(Nat.digits 10 x).length+x) a

theorem eval_concat (l : List ℕ) : eval l 0 = (concatNum l : ℤ) := by
  have h (s : List ℕ) (a : ℕ) : eval s a =
      (s.foldl (fun r x => r*10^(Nat.digits 10 x).length+x) a : ℕ) := by
    induction s generalizing a with
    | nil => rfl
    | cons x s ih => simpa [eval] using ih (a*10^(Nat.digits 10 x).length+x)
  exact h l 0

theorem eval_append (l s : List ℕ) (a : ℤ) : eval (l++s) a = eval s (eval l a) :=
  List.foldl_append

private theorem eval_chunks {k : ℕ} (f : Fin k → List ℕ) (B : ℤ) (p : Fin k → ℤ)
    (step : ∀ i a, eval (f i) a = a*B+p i) (a : ℤ) :
    eval (chunks f) a = a*B^k + ∑ i, p i * B^i.val := by
  induction k with
  | zero => simp [chunks,eval]
  | succ k ih =>
    have h : chunks f = chunks (fun j => f j.succ) ++ f 0 := by
      simp [chunks,List.ofFn_succ]
    rw [h,eval_append,step,ih (fun j => f j.succ) (fun j => p j.succ) (fun j => step j.succ),
      Fin.sum_univ_succ,add_mul,Finset.sum_mul]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,←mul_assoc]
    ring

def adjValue (B : ℤ) (v : Block) (b : Bool) : ℤ :=
  if b then ((v 0 * B + v 1)*B + v 2)*B+v 3
  else ((v 1 * B + v 0)*B + v 3)*B+v 2

def leftValue (B : ℤ) (v : Block) (b : Bool) : ℤ :=
  if b then v 0 * B + v 2 else v 1 * B + v 3

def rightValue (B : ℤ) (v : Block) (b : Bool) : ℤ :=
  if b then v 1 * B + v 3 else v 0 * B + v 2

def powerSum {k : ℕ} (p : Fin k → ℤ) (B : ℤ) : ℤ :=
  ∑ i, p i * B^i.val

theorem script_value {k t : ℕ} (v : Fin k → Block) (w : Fin t → Block)
    (i : Fin k → Bool) (j : Fin t → Bool) (z y x d e : ℕ) (pre : List ℕ)
    (hv : ∀ a b, (Nat.digits 10 (v a b)).length = d)
    (hw : ∀ a b, (Nat.digits 10 (w a b)).length = d)
    (hz : (Nat.digits 10 z).length=e)
    (hy : (Nat.digits 10 y).length=d) (hx : (Nat.digits 10 x).length=d) :
    let B : ℤ := 10^d
    let E : ℤ := 10^e
    let A := powerSum (fun a => adjValue B (v a) (i a)) (B^4)
    let L := powerSum (fun a => leftValue B (w a) (j a)) (B^2)
    let R := powerSum (fun a => rightValue B (w a) (j a)) (B^2)
    (concatNum (pre ++ script v w i j z y x) : ℤ) =
      ((((eval pre 0*(B^4)^k+A)*(B^2)^t+L)*E+z)*(B^2)^t+R)*B^2+y*B+x := by
  let B : ℤ := 10^d
  have adj (p : Fin k) (s : ℤ) : eval (adjacent (v p) (i p)) s = s*B^4 + adjValue B (v p) (i p) := by
    cases ii : i p <;> simp [eval,adjacent,adjValue,hv,B] <;> ring
  have left (p : Fin t) (s : ℤ) : eval (leftPart (w p) (j p)) s = s*B^2 + leftValue B (w p) (j p) := by
    cases jj : j p <;> simp [eval,leftPart,leftValue,hw,B] <;> ring
  have right (p : Fin t) (s : ℤ) : eval (rightPart (w p) (j p)) s = s*B^2 + rightValue B (w p) (j p) := by
    cases jj : j p <;> simp [eval,rightPart,rightValue,hw,B] <;> ring
  dsimp only
  rw [←eval_concat,eval_append]
  simp only [script,eval_append,eval_chunks _ _ _ adj,eval_chunks _ _ _ left,eval_chunks _ _ _ right]
  simp [eval,hz,hy,hx,powerSum,B]
  ring

end MurthyLayout

namespace MurthyLayout
open OMA.S_oeis_a096135
open Finset

def coeff (s D : ℕ) : ℕ := 10^s*(10^D-1)
def adjRight (d e t j : ℕ) := (d*4)*j + d*(2*t)+e+d*(2*t)+d*2
def crossRight (d j : ℕ) := (d*2)*j+d*2

def inc (C D : ℕ) (v : Block) : ℤ :=
  (C:ℤ)*((v 0:ℤ)-v 1)+(D:ℤ)*((v 2:ℤ)-v 3)

def adjInc (d e t j : ℕ) (v : Block) :=
  inc (coeff (adjRight d e t j + d*2) d) (coeff (adjRight d e t j) d) v

def crossInc (d e t j : ℕ) (v : Block) :=
  inc (coeff (crossRight d j+d) (d*(2*t)+e)) (coeff (crossRight d j) (d*(2*t)+e)) v

private theorem coeff_cast (s D : ℕ) : (coeff s D : ℤ) = 10^s*((10:ℤ)^D-1) := by
  simp [coeff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1 ≤ (10:ℕ)^D)]

private theorem adj_sums {k : ℕ} (v : Fin k → Block) (i : Fin k → Bool) (d e t : ℕ) :
    let B : ℤ := 10^d
    let E : ℤ := 10^e
    let A := fun bit : Fin k → Bool => powerSum (fun p => adjValue B (v p) (bit p)) (B^4)
    (A i - A (fun _ => false))*((B^2)^t*E*(B^2)^t*B^2)
      = ∑ p, if i p then adjInc d e t p.val (v p) else 0 := by
  dsimp only [powerSum]
  rw [sub_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h : i p <;> simp [adjValue,adjInc,inc,coeff_cast,adjRight,pow_add,pow_mul] <;> ring

private theorem cross_sums {t : ℕ} (w : Fin t → Block) (j : Fin t → Bool) (d e : ℕ) :
    let B : ℤ := 10^d
    let E : ℤ := 10^e
    let L := fun bit : Fin t → Bool => powerSum (fun p => leftValue B (w p) (bit p)) (B^2)
    let R := fun bit : Fin t → Bool => powerSum (fun p => rightValue B (w p) (bit p)) (B^2)
    (L j - L (fun _ => false))*(E*(B^2)^t*B^2) + (R j - R (fun _ => false))*B^2 =
      ∑ p, if j p then crossInc d e t p.val (w p) else 0 := by
  dsimp only [powerSum]
  simp only [sub_mul,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h : j p <;> simp [leftValue,rightValue,crossInc,inc,coeff_cast,crossRight,pow_add,pow_mul] <;> ring

theorem effects {k t : ℕ} (v : Fin k → Block) (w : Fin t → Block)
    (z y x d e : ℕ) (pre : List ℕ)
    (hv : ∀ a b, (Nat.digits 10 (v a b)).length = d)
    (hw : ∀ a b, (Nat.digits 10 (w a b)).length = d)
    (hz : (Nat.digits 10 z).length=e) (hy : (Nat.digits 10 y).length=d) (hx : (Nat.digits 10 x).length=d) :
    let V := fun i j => (concatNum (pre ++ script v w i j z y x) : ℤ)
    (∀ i j, V i j - V (fun _ => false) j =
      ∑ p, if i p then adjInc d e t p.val (v p) else 0) ∧
    (∀ i j, V i j - V i (fun _ => false) =
      ∑ p, if j p then crossInc d e t p.val (w p) else 0) := by
  dsimp only
  constructor
  · intro i j
    simp only [script_value v w _ _ z y x d e pre hv hw hz hy hx]
    rw [←adj_sums v i d e t]
    ring
  · intro i j
    simp only [script_value v w _ _ z y x d e pre hv hw hz hy hx]
    rw [←cross_sums w j d e]
    ring
end MurthyLayout

namespace MurthyCoeff

private theorem dvd_decimal (t d : ℕ) : t ∣ 10^d-1 ↔ (10:ZMod t)^d=1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ (10:ℕ)^d from Nat.one_le_pow _ _ (by decide))]
  simp [sub_eq_zero]

theorem adjacent_gcd {u : ℕ} (hu : Nat.Coprime 10 u) (s d : ℕ) :
    Nat.gcd (10^s*(10^d-1)) u = Nat.gcd u (10^d-1) := by
  rw [(hu.pow_left s).gcd_mul_left_cancel, Nat.gcd_comm]

theorem crossing_gcd {u : ℕ} (hu : Nat.Coprime 10 u) (s d e L : ℕ)
    (neigh : e=d+1 ∨ d=e+1) :
    let g := Nat.gcd u (10^d-1)
    Nat.gcd (10^s*(10^(d*L+e)-1)) g = Nat.gcd g 9 := by
  let g := Nat.gcd u (10^d-1)
  change Nat.gcd _ g = Nat.gcd g 9
  have hgu : g ∣ u := Nat.gcd_dvd_left _ _
  have hgc := (hu.of_dvd_right hgu).pow_left s
  rw [hgc.gcd_mul_left_cancel]
  apply Nat.dvd_antisymm
  · let t := Nat.gcd (10^(d*L+e)-1) g
    have hg : t ∣ g := Nat.gcd_dvd_right _ _
    apply Nat.dvd_gcd hg
    have hd := (dvd_decimal t d).1 (hg.trans (Nat.gcd_dvd_right _ _))
    have hc := (dvd_decimal t (d*L+e)).1 (Nat.gcd_dvd_left _ _)
    rw [pow_add,pow_mul,hd,one_pow,one_mul] at hc
    have ht : (10:ZMod t)=1 := by
      rcases neigh with rfl|rfl
      · simpa [pow_succ,hd] using hc
      · simpa [pow_succ,hc] using hd
    exact (dvd_decimal t 1).2 (by simpa using ht)
  · let t := Nat.gcd g 9
    have ht : (10:ZMod t)=1 := by
      have h := (dvd_decimal t 1).1 (Nat.gcd_dvd_right g 9)
      simpa using h
    exact Nat.dvd_gcd ((dvd_decimal t _).2 (by simp [ht])) (Nat.gcd_dvd_left _ _)

theorem coefficient_unit {C M t : ℕ} (h:C.gcd M=t) (ht:0<t) :
    IsUnit (((C/t:ℕ):ZMod (M/t))) := by
  subst t
  exact (ZMod.isUnit_iff_coprime _ _).2 (Nat.coprime_div_gcd_div_gcd ht)
end MurthyCoeff

namespace MurthyCoeff

theorem lift_increment {M t C D : ℕ} (hM:t∣M) (hC:t∣C) (hD:t∣D) (x y w : ℤ)
    (eq : ((C/t:ℕ):ZMod (M/t))*(x:ZMod (M/t)) +
      ((D/t:ℕ):ZMod (M/t))*(y:ZMod (M/t)) = (w:ZMod (M/t))) :
    (M:ℤ) ∣ (C:ℤ)*x + (D:ℤ)*y - t*w := by
  have h : ((M/t:ℕ):ℤ) ∣ ((C/t:ℕ):ℤ)*x+((D/t:ℕ):ℤ)*y-w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact sub_eq_zero.mpr eq
  have eM : (t:ℤ)*((M/t:ℕ):ℤ)=M := by exact_mod_cast Nat.mul_div_cancel' hM
  have eC : (t:ℤ)*((C/t:ℕ):ℤ)=C := by exact_mod_cast Nat.mul_div_cancel' hC
  have eD : (t:ℤ)*((D/t:ℕ):ℤ)=D := by exact_mod_cast Nat.mul_div_cancel' hD
  obtain ⟨q,hq⟩ := h
  refine ⟨q,?_⟩
  linear_combination (t:ℤ)*hq - x*eC - y*eD + q*eM

end MurthyCoeff

namespace MurthyCoeff
open Finset

theorem binary_selection {g m : ℕ} [NeZero m] (C : ℤ) (base : (g:ℤ)∣C) :
    ∃ S : Finset ℕ, (∀ j∈S, j<Nat.clog 2 m) ∧
    ((g*m:ℕ):ℤ) ∣ C + g*(∑ j∈S, (2:ℤ)^j) := by
  obtain ⟨w,rfl⟩ := base
  let v : ZMod m := -(w:ZMod m)
  let S := v.val.bitIndices.toFinset
  have val : (∑ j∈S, (2:ℕ)^j) = v.val := by
    rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]
  refine ⟨S,?_,?_⟩
  · intro j hj
    have le : 2^j ≤ v.val := val ▸ Finset.single_le_sum (f:=fun i => (2:ℕ)^i) (by intros; exact Nat.zero_le _) hj
    exact (Nat.pow_lt_pow_iff_right (by decide)).1
      ((le.trans_lt v.val_lt).trans_le (Nat.le_pow_clog (by decide) m))
  · have eq : (∑ j∈S, (2:ℤ)^j) = v.val := by exact_mod_cast val
    rw [eq,Nat.cast_mul,← mul_add]
    apply mul_dvd_mul_left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [v]

theorem actual_repair {g m : ℕ} [NeZero m] (C : ℤ) (base : (g:ℤ)∣C)
    (actual : Finset ℕ → ℤ)
    (increments : ∀ S : Finset ℕ, (∀ j∈S, j<Nat.clog 2 m) →
      ((g*m:ℕ):ℤ) ∣ actual S - (C + g*(∑ j∈S, (2:ℤ)^j))) :
    ∃ S : Finset ℕ, (∀ j∈S, j<Nat.clog 2 m) ∧ ((g*m:ℕ):ℤ) ∣ actual S := by
  obtain ⟨S,hs,hv⟩ := binary_selection (m:=m) C base
  exact ⟨S,hs,(dvd_sub_left hv).1 (increments S hs)⟩

end MurthyCoeff

open Finset
namespace MurthyCoeff

def selected {k : ℕ} (on : Fin k → Bool) : ℤ :=
  ∑ i : Fin k, if on i then (2:ℤ)^i.val else 0

theorem choose_phase {M t : ℕ} (hm : 0 < M/t) (division:t∣M) (C : ℤ)
    (initial : (t:ℤ)∣C) (actual : (Fin (Nat.clog 2 (M/t)) → Bool) → ℤ)
    (increments : ∀ on, (M:ℤ) ∣ actual on - (C+t*selected on)) :
    ∃ on, (M:ℤ) ∣ actual on := by
  let _ : NeZero (M/t) := ⟨hm.ne'⟩
  obtain ⟨S,hs,hv⟩ := binary_selection (m:=M/t) C initial
  let k := Nat.clog 2 (M/t)
  let on (i : Fin k) := decide (i.val ∈ S)
  have val : selected on = ∑ i ∈ S,(2:ℤ)^i := by
    unfold selected
    simp only [on, decide_eq_true_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ∈ S then (2:ℤ)^i else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range, and_iff_right_iff_imp]
    exact hs j
  rw [Nat.mul_div_cancel' division,←val] at hv
  exact ⟨on,(dvd_sub_left hv).1 (increments on)⟩

theorem choose_both {u g h : ℕ} (hg : g∣u) (hh : h∣g)
    (um : 0 < u/g) (gm : 0 < g/h)
    (val : (Fin (Nat.clog 2 (u/g)) → Bool) → (Fin (Nat.clog 2 (g/h)) → Bool) → ℕ)
    (initial : h ∣ val (fun _ => false) (fun _ => false))
    (cross : ∀ j, (g:ℤ) ∣ (val (fun _ => false) j : ℤ) -
      (val (fun _ => false) (fun _ => false) + (h:ℤ)*selected j))
    (adj : ∀ i j, (u:ℤ) ∣ (val i j : ℤ) -
      (val (fun _ => false) j + (g:ℤ)*selected i)) :
    ∃ i j, u ∣ val i j := by
  obtain ⟨j,hj⟩ := choose_phase gm hh _ (Int.natCast_dvd_natCast.mpr initial) _ cross
  obtain ⟨i,hi⟩ := choose_phase um hg _ hj _ (fun i => adj i j)
  exact ⟨i,j,Int.natCast_dvd_natCast.mp hi⟩
end MurthyCoeff

namespace MurthyLayout

theorem stage {n lo len M t : ℕ} (hn : 1024≤n) (Mpos : 0<M) (tp : 0<t) (td : t∣M)
    (odd : Odd M) (mn : M≤n) (major : n≤2*len)
    (C D : Fin (Nat.clog 2 (M/t)) → ℕ) (Cs : ∀ i, (C i).gcd M=t) (Ds : ∀ i, (D i).gcd M=t)
    (S : Finset ℕ) (room : 16*(S.card+4*Nat.clog 2 (M/t))≤n) :
    ∃ v : Fin (Nat.clog 2 (M/t)) → Block,
      Function.Injective (fun z : Fin (Nat.clog 2 (M/t)) × Fin 4 => v z.1 z.2) ∧
      (∀ i j, lo ≤ v i j ∧ v i j < lo+len ∧ v i j ∉ S) ∧
      ∀ i, (M:ℤ) ∣ inc (C i) (D i) (v i) - (t:ℤ)*2^i.val := by
  have pm : 0<M/t := Nat.div_pos (Nat.le_of_dvd Mpos td) tp
  let _ : NeZero (M/t) := ⟨pm.ne'⟩
  let k := Nat.clog 2 (M/t)
  have hm (_i : Fin k) : 1 < M/t := by
    by_contra! hz
    have he : M/t=1 := by omega
    have hi := _i.isLt
    simpa [k,he] using hi
  have hC (i : Fin k) := MurthyCoeff.coefficient_unit (Cs i) tp
  have hD (i : Fin k) := MurthyCoeff.coefficient_unit (Ds i) tp
  obtain ⟨v,hv,member,value⟩ := MurthySwitch.batch (lo:=lo) (fun _ : Fin k => M/t)
    hn hm (fun _ => odd.of_dvd_nat (Nat.div_dvd_of_dvd td)) (fun _ => (Nat.div_le_self ..).trans mn)
    major S room (fun i => (hC i).unit) (fun i => (hD i).unit) (fun i => (2:ZMod (M/t))^i.val)
  refine ⟨v,hv,member,fun i => ?_⟩
  apply MurthyCoeff.lift_increment td ((Cs i) ▸ Nat.gcd_dvd_left _ _) ((Ds i) ▸ Nat.gcd_dvd_left _ _)
  simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,IsUnit.unit_spec] using value i

theorem aggregate {k M t : ℕ} (f : Fin k → ℤ) (on : Fin k → Bool)
    (h : ∀ i, (M:ℤ)∣f i - (t:ℤ)*2^i.val) :
    (M:ℤ) ∣ (∑ i, if on i then f i else 0) - t*MurthyCoeff.selected on := by
  simp only [MurthyCoeff.selected,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  cases b : on i
  · simp
  · simpa using h i
end MurthyLayout

namespace MurthyCoeff

theorem room_for_switches {n mOne mTwo : ℕ} (hn : 1024≤n) (h₁ : 0 < mOne) (h₂ : 0 < mTwo)
    (hm : mOne*mTwo ≤ n) : 16 * (4 * (Nat.clog 2 mOne + Nat.clog 2 mTwo) + 6) ≤ n := by
  have add : Nat.log 2 mOne + Nat.log 2 mTwo ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 h₁.ne') (Nat.pow_log_le_self 2 h₂.ne')).trans hm
  have clog (x : ℕ) : Nat.clog 2 x ≤ Nat.log 2 x+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_succ_log_self (by decide) x).le
  have exp (k : ℕ) (hk : 10≤k) : 16*(4*(k+2)+6) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hk : 10 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hi := (exp _ hk).trans (Nat.pow_log_le_self 2 (by omega : n≠0))
  have h1 := clog mOne
  have h2 := clog mTwo
  omega

end MurthyCoeff

open OMA.S_oeis_a096135
namespace MurthyCoeff

private theorem ten_one {h : ℕ} (h9 : h∣9) : (10:ZMod h)=1 := by
  have hv := (ZMod.natCast_eq_zero_iff 9 h).2 h9
  norm_num at hv ⊢
  linear_combination hv

private theorem value_sum {h : ℕ} (h9 : h∣9) (l : List ℕ) (z : ℕ) :
    (((l.foldl (fun acc x => acc*10^(Nat.digits 10 x).length+x) z : ℕ) : ZMod h)) = z + (l.sum:ℕ) := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih,ten_one h9,add_assoc]

theorem automatic {n h : ℕ} (hn : h∣n) (h9 : h∣9) {l : List ℕ} (hl : l.Perm (rowNums n)) :
    h ∣ concatNum l := by
  have hcop : h.Coprime 2 := (show Nat.Coprime 9 2 by decide).of_dvd_left h9
  have heven : 2 ∣ n*(n-1) := by
    rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
    · exact dvd_mul_of_dvd_left (by exact ⟨k,by omega⟩) _
    · exact dvd_mul_of_dvd_right (by exact ⟨k,by omega⟩) _
  have hd : h ∣ n*(n-1)/2 := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' heven]
    exact dvd_mul_of_dvd_left hn _
  have hs : h ∣ (rowNums n).sum := by
    rw [rowNums,List.sum_range',mul_one]
    exact dvd_add (dvd_mul_of_dvd_left hn _) hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [concatNum,value_sum h9,hl.sum_eq] using (ZMod.natCast_eq_zero_iff _ _).2 hs
end MurthyCoeff

namespace MurthyLayout
open OMA.S_oeis_a096135
theorem realize {n u lo len d e z y x : ℕ} (hn : 1024 ≤ n) (upos : 0 < u)
    (un : u ∣ n) (cop : Nat.Coprime 10 u) (major : n ≤ 2*len)
    (neigh : e=d+1 ∨ d=e+1)
    (interval : ∀ a, lo≤a → a<lo+len → a ∈ rowNums n ∧ (Nat.digits 10 a).length=d)
    (zmem : z ∈ rowNums n) (ymem : y ∈ rowNums n) (xmem : x ∈ rowNums n)
    (hwz : (Nat.digits 10 z).length=e) (hwy : (Nat.digits 10 y).length=d)
    (hwx : (Nat.digits 10 x).length=d) (nod : [z,y,x].Nodup) :
    ∃ l : List ℕ, (l++[y,x]).Perm (rowNums n) ∧ u ∣ concatNum (l++[y,x])
    := by
  classical
  let g := u.gcd (10^d-1)
  let h := g.gcd 9
  let k := Nat.clog 2 (u/g)
  let t := Nat.clog 2 (g/h)
  have gd : g∣u := Nat.gcd_dvd_left .. 
  have hd : h∣g := Nat.gcd_dvd_left ..
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ upos
  have hp : 0<h := Nat.gcd_pos_of_pos_left _ gp
  have uquot := Nat.div_pos (Nat.le_of_dvd upos gd) gp
  have gquot := Nat.div_pos (Nat.le_of_dvd gp hd) hp
  have ople : u/g*(g/h)≤n := calc
    _ ≤ (u/g)*g := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
    _ = u := Nat.div_mul_cancel gd
    _ ≤ n := Nat.le_of_dvd (by omega) un
  have budget : 16*(4*(k+t)+6)≤n := MurthyCoeff.room_for_switches hn uquot gquot ople
  let S := [z,y,x].toFinset
  have sc : S.card ≤ 3 := List.toFinset_card_le ..
  have ou : Odd u := Nat.Coprime.odd_of_left (Nat.Coprime.of_dvd_left (by decide : 2∣10) cop)
  let A (i : Fin k) := coeff (adjRight d e t i.val+d*2) d
  let B (i : Fin k) := coeff (adjRight d e t i.val) d
  let C (i : Fin t) := coeff (crossRight d i.val+d) (d*(2*t)+e)
  let D (i : Fin t) := coeff (crossRight d i.val) (d*(2*t)+e)
  have un' := Nat.le_of_dvd (by omega : 0<n) un
  obtain ⟨v,injv,hv,iv⟩ := stage (lo:=lo) hn upos gp gd ou un' major A B
    (fun _ => MurthyCoeff.adjacent_gcd cop _ _) (fun _ => MurthyCoeff.adjacent_gcd cop _ _) S (by omega)
  let seen := Finset.univ.image (fun r : Fin k × Fin 4 => v r.1 r.2)
  have seen_card : seen.card ≤ 4*k := by
    simpa [seen,Nat.mul_comm] using (Finset.card_image_le (s:=Finset.univ) (f:=fun r : Fin k × Fin 4 => v r.1 r.2))
  have unioncard := Finset.card_union_le S seen
  obtain ⟨w,injw,hw,iw⟩ := stage (lo:=lo) hn gp hp hd (ou.of_dvd_nat gd) ((Nat.le_of_dvd upos gd).trans un') major C D
    (fun _ => MurthyCoeff.crossing_gcd cop _ _ _ _ neigh)
    (fun _ => MurthyCoeff.crossing_gcd cop _ _ _ _ neigh) (S∪seen) (by omega)
  have allP : (canon v ++ canon w ++ [z,y,x]).Nodup := by
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨canon_nodup v injv,canon_nodup w injw,?_⟩,nod,?_⟩
    · rintro a ha b hb rfl
      obtain ⟨i,j,rfl⟩ := mem_canon.mp ha
      obtain ⟨i',j',he⟩ := mem_canon.mp hb
      exact (hw i' j').2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,he.symm⟩))
    · rintro a ha b hb rfl
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨i,j,rfl⟩ := mem_canon.mp ha
        exact (hv i j).2.2 (List.mem_toFinset.mpr hb)
      · obtain ⟨i,j,rfl⟩ := mem_canon.mp ha
        exact (hw i j).2.2 (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))
  have memP : (canon v ++ canon w ++ [z,y,x]) ⊆ rowNums n := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (h1|h2)|h3
    · obtain ⟨i,j,rfl⟩ := mem_canon.mp h1
      exact (interval _ (hv i j).1 (hv i j).2.1).1
    · obtain ⟨i,j,rfl⟩ := mem_canon.mp h2
      exact (interval _ (hw i j).1 (hw i j).2.1).1
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h3
      rcases h3 with rfl|rfl|rfl <;> assumption
  obtain ⟨pre,perm⟩ := fill allP memP
  let V (i : Fin k → Bool) (j : Fin t → Bool) := concatNum (pre ++ script v w i j z y x)
  have perms (i : Fin k → Bool) (j : Fin t → Bool) :
      (pre ++ script v w i j z y x).Perm (rowNums n) :=
    ((script_perm v w i j z y x).append_left pre).trans perm
  have ini : h ∣ V (fun _ => false) (fun _ => false) :=
    MurthyCoeff.automatic (hd.trans (gd.trans un)) (Nat.gcd_dvd_right _ _) (perms _ _)
  obtain ⟨adj,cross⟩ := effects v w z y x d e pre
    (fun i j => (interval _ (hv i j).1 (hv i j).2.1).2)
    (fun i j => (interval _ (hw i j).1 (hw i j).2.1).2) hwz hwy hwx
  obtain ⟨i,j,divides⟩ := MurthyCoeff.choose_both gd hd uquot gquot V ini (by
    intro j
    rw [←sub_sub]
    change (g:ℤ) ∣ (_ - _) - _
    rw [cross (fun _ => false) j]
    exact aggregate _ _ iw) (by
    intro i j
    rw [←sub_sub]
    change (u:ℤ) ∣ (_ - _) - _
    rw [adj i j]
    exact aggregate _ _ iv)
  let front := pre ++ (chunks (fun a => adjacent (v a) (i a)) ++ chunks (fun a => leftPart (w a) (j a)) ++
    [z] ++ chunks (fun a => rightPart (w a) (j a)))
  have layout : pre ++ script v w i j z y x = front ++ [y,x] := (List.append_assoc ..).symm
  exact ⟨front,layout ▸ perms i j,layout ▸ (show u∣concatNum (pre ++ script v w i j z y x) from divides)⟩
end MurthyLayout

theorem OMA.solution : type_of% @OMA.S_oeis_a096135.main :=
  MurthyFinish.from_layout @MurthyLayout.realize
