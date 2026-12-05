import OMAStatements.S_oeis_a367467

/-!
# A367467

Neal Gersh Tolunsky defined the sequence. Thomas Scheuerle proposed the three formulas.
Sudharsan Rajendiran formalized the statement. The partition proof uses Mathlib's
formalization of Rayleigh's theorem on complementary Beatty sequences, by Jason Yuen.
The first two mex columns agree with the known A086377 and A080652 formulas.
Bosma, Dekking and Steiner proved the A086377 formula. Here both mex values are
verified directly for the recursion used in the statement.

H(j) are reached positions, E(k) are missing positions, and V(k) is the destination
of E(k). The mex triple is (X(k), X(k)+1, Z(k)).
-/

/- Arithmetic of the two complementary slopes and their shifted Beatty sequences. -/

namespace Wythoff
open OMA.S_oeis_a367467
noncomputable section
abbrev s : ℝ := Real.sqrt 2
abbrev r : ℝ := s/2
abbrev d : ℝ := 1+r
abbrev e : ℝ := 2+s
theorem ss : s*s=2 := by exact (Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ)))
theorem s1 : 1 < s := by nlinarith [ss, Real.sqrt_nonneg (2:ℝ)]
theorem s2 : s < 2 := by nlinarith [ss, s1]
theorem sr : s*r=1 := by unfold r; nlinarith [ss]
theorem invS : 1/s=r := (div_eq_iff (by linarith [s1] : s ≠ 0)).2 (by linarith [sr, mul_comm r s])
def F (b : ℝ) (j : ℕ) : ℕ := ⌊(j:ℝ)*b⌋₊ + 1
abbrev H := F s
def Q (j : ℕ) := H j + j
abbrev E := F e
abbrev V (k : ℕ) := F d (2*k+1)
abbrev R (n : ℕ) := ⌊(n:ℝ)*r⌋₊
theorem F_pos (b : ℝ) (j : ℕ) : 0 < F b j := Nat.zero_lt_succ _
theorem F_strict {b : ℝ} (hb : 1 ≤ b) : StrictMono (F b) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h : (j:ℝ)*b + 1 ≤ ((j+1:ℕ):ℝ)*b := by push_cast; linarith
  have hp : 0 ≤ (j:ℝ)*b := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h' := Nat.floor_mono h
  rw [Nat.floor_add_one hp] at h'
  unfold F
  omega
theorem H_strict : StrictMono H := F_strict s1.le
theorem E_strict : StrictMono E := F_strict (by unfold e; linarith [s1])
theorem D_strict : StrictMono (F d) := F_strict (by unfold d r; linarith [s1])
theorem Q_strict : StrictMono Q := fun _ _ hij => Nat.add_lt_add_of_lt_of_le (H_strict hij) hij.le
theorem V_strict : StrictMono V := fun _ _ hij => D_strict (by omega)
theorem Q_eq (j : ℕ) : Q j = F (1+s) j := by
  unfold Q H F
  rw [show (j:ℝ)*(1+s)=j*s+j by ring, Nat.floor_add_natCast (by positivity)]
  omega
theorem E_eq (k : ℕ) : E k = F d (2*k) := by unfold E F e d r; push_cast; ring_nf
theorem E_lt_V (k : ℕ) : E k < V k := by rw [E_eq]; exact D_strict (by omega)
theorem c_eq (k : ℕ) : c k = E k := by
  unfold c E F e s
  congr 2
  apply (div_eq_iff (by linarith [s1] : Real.sqrt 2 - 1 ≠ 0)).2
  have := congrArg (fun x : ℝ => (k:ℝ)*x) ss
  dsimp [s] at this
  nlinarith
theorem U_eq (k : ℕ) : U (k+1) = V k := by
  unfold U V F d r s
  push_cast
  have hp : 0 ≤ (2*(k:ℝ)+1)*(1+Real.sqrt 2/2) := by positivity
  rw [Int.natCast_floor_eq_floor hp, ← Int.floor_add_one]
  congr 1
  ring
theorem R_H (j : ℕ) : R (H j) = j := by
  have hp : 0 ≤ (j:ℝ)*s := by positivity
  have lo := Nat.floor_le hp
  have hi := Nat.lt_floor_add_one ((j:ℝ)*s)
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (H j:ℝ)*r)).2
  unfold H F
  push_cast
  have hr : 0 < r := by unfold r; linarith [s1]
  have ht : ((j:ℝ)*s)*r = j := by rw [mul_assoc, sr, mul_one]
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hi hr, mul_le_mul_of_nonneg_right lo hr.le, (show r < 1 by unfold r; linarith [s2])]
theorem floor_sum (n : ℕ) : ⌊(n:ℝ)*(1+1/Real.sqrt 2)⌋ = (n:ℤ) + R n := by
  rw [show 1/Real.sqrt 2=r from invS, mul_add, mul_one, add_comm (n:ℝ), Int.floor_add_natCast,
    Int.natCast_floor_eq_floor (by positivity : 0 ≤ (n:ℝ)*r), add_comm]
end
end Wythoff

/- The positive jump destinations split into the ordinary jumps Q and the exceptional jumps V. -/

namespace Wythoff
open scoped symmDiff
noncomputable section
def Hits (f : ℕ → ℕ) (n : ℕ) := ∃ j, 0 < j ∧ f j = n
theorem beatty_mem (b : ℝ) (hb : 0 < b) (n : ℕ) :
    ((n:ℤ) ∈ {beattySeq b k | k > 0}) ↔ Hits (F b) (n+1) := by
  constructor
  · rintro ⟨k,hk,he⟩
    lift k to ℕ using hk.le
    exact ⟨k,by exact_mod_cast hk,by
      unfold F
      unfold beattySeq at he
      push_cast at he
      have hp : 0 ≤ (k:ℝ)*b := by positivity
      rw [← Int.natCast_floor_eq_floor hp] at he
      omega⟩
  · rintro ⟨k,hk,he⟩
    refine ⟨(k:ℤ),by exact_mod_cast hk,?_⟩
    unfold beattySeq
    push_cast
    rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ (k:ℝ)*b)]
    unfold F at he
    omega
theorem beatty_partition {b b' : ℝ} (hc : b.HolderConjugate b') (hi : Irrational b)
    {n : ℕ} (hn : 0 < n) :
    (Hits (F b) n ↔ ¬ ∃ k, F b' k = n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases m with
  | zero =>
    have hz : F b' 0 = 1 := by simp [F]
    change Hits (F b) 1 ↔ ¬ ∃ k, F b' k = 1
    constructor
    · rintro ⟨i,hi',he⟩
      have hh := F_strict hc.lt.le hi'
      rw [he] at hh
      simp [F] at hh
    · intro h
      exact (h ⟨0,hz⟩).elim
  | succ m =>
    let l := m+1
    have hm : (l:ℤ) ∈ {n : ℤ | 0 < n} := by dsimp [l]; positivity
    rw [← Irrational.beattySeq_symmDiff_beattySeq_pos hc hi, Set.mem_symmDiff,
      beatty_mem _ hc.pos, beatty_mem _ hc.symm.pos] at hm
    have conv : Hits (F b') (l+1) ↔ ∃ k, F b' k = l+1 := by
      constructor
      · rintro ⟨k,_,hk⟩; exact ⟨k,hk⟩
      · rintro ⟨k,hk⟩
        refine ⟨k,?_,hk⟩
        by_contra! hz
        have : k=0 := by omega
        subst k
        simp [F,l] at hk
    change Hits (F b) (l+1) ↔ _
    rw [← conv]
    tauto
theorem partH {n : ℕ} (hn : 0 < n) : Hits H n ↔ ¬ ∃ k, E k = n := by
  apply beatty_partition _ irrational_sqrt_two hn
  rw [Real.holderConjugate_iff_eq_conjExponent s1]
  apply (eq_div_iff (by linarith [s1] : s-1 ≠ 0)).2
  unfold e
  nlinarith [ss]
theorem partQ {n : ℕ} (hn : 0 < n) : Hits Q n ↔ ¬ ∃ k, F d k = n := by
  have h : (1+s).HolderConjugate d := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by linarith [s1])]
    apply (eq_div_iff (by linarith [s1] : 1+s-1 ≠ 0)).2
    unfold d r
    nlinarith [ss]
  simpa only [Hits,Q_eq] using beatty_partition h (by simpa using irrational_sqrt_two.natCast_add 1) hn
theorem evenOdd (n : ℕ) : (∃ j, F d j = n) ↔ (∃ k, E k = n) ∨ (∃ k, V k = n) := by
  constructor
  · rintro ⟨j,hj⟩
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Or.inl ⟨k,by rw [E_eq, show 2*k=j by omega]; exact hj⟩
    · exact Or.inr ⟨k,by unfold V; rw [show 2*k+1=j by omega]; exact hj⟩
  · rintro (⟨k,hk⟩|⟨k,hk⟩)
    · exact ⟨2*k,(E_eq k).symm.trans hk⟩
    · exact ⟨2*k+1,hk⟩
theorem notEV (i j : ℕ) : E i ≠ V j := by
  rw [E_eq]
  intro h
  have := D_strict.injective h
  omega
theorem imageH {n : ℕ} (hn : 0 < n) : Hits H n ↔ Hits Q n ∨ ∃ k, V k = n := by
  rw [partH hn,partQ hn,evenOdd]
  have : ¬ ((∃ k,E k = n) ∧ ∃ k,V k = n) := by
    rintro ⟨⟨i,hi⟩,j,hj⟩; exact notEV i j (hi.trans hj.symm)
  tauto
theorem notQV (i j : ℕ) (hi : 0 < i) : Q i ≠ V j := by
  intro h
  exact (partQ (F_pos d _)).mp ⟨i,hi,h⟩ ⟨2*j+1,rfl⟩
theorem betweenQ {k n : ℕ} (h₁ : E k < n) (h₂ : n < V k) : Hits Q n := by
  apply (partQ (by omega)).2
  rintro ⟨j,rfl⟩
  rw [E_eq] at h₁
  have := D_strict.lt_iff_lt.mp h₁
  have := D_strict.lt_iff_lt.mp h₂
  omega
end
end Wythoff

/- An explicit infinite valid continuation and the obstruction to every smaller prefix choice. -/

namespace Wythoff
open OMA.S_oeis_a367467
noncomputable section
open Classical in
def f (n : ℕ) := if h : ∃ k, E k = n then V h.choose - n else R n
theorem f_H {j : ℕ} (hj : 0 < j) : f (H j)=j := by
  have hh := (partH (F_pos s j)).mp ⟨j,hj,rfl⟩
  simp [f,hh,R_H]
theorem f_E (k : ℕ) : f (E k)=V k - E k := by
  have he : ∃ i, E i=E k := ⟨k,rfl⟩
  simp [f,E_strict.injective he.choose_spec]
def J (n : ℕ) := n+f n
theorem j_H {j : ℕ} (hj : 0 < j) : J (H j)=Q j := by simp [J,f_H hj,Q]
theorem j_E (k : ℕ) : J (E k)=V k := by unfold J; rw [f_E]; have := E_lt_V k; omega
theorem casesHE {n : ℕ} (hn : 0 < n) : Hits H n ∨ ∃ k,E k = n := by
  rw [partH hn]; tauto
theorem fpos {n : ℕ} (hn : 0 < n) : 0 < f n := by
  rcases casesHE hn with ⟨j,hj,rfl⟩|⟨k,rfl⟩
  · rwa [f_H hj]
  · rw [f_E]; exact Nat.sub_pos_of_lt (E_lt_V k)
theorem J_hit {n : ℕ} (hn : 0 < n) : Hits H (J n) := by
  have hp : 0 < J n := by unfold J; omega
  rw [imageH hp]
  rcases casesHE hn with ⟨j,hj,rfl⟩|⟨k,rfl⟩
  · exact Or.inl ⟨j,hj,(j_H hj).symm⟩
  · exact Or.inr ⟨k,(j_E k).symm⟩
theorem J_inj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : J m=J n) : m = n := by
  rcases casesHE hm with ⟨i,hi,rfl⟩|⟨i,rfl⟩ <;> rcases casesHE hn with ⟨j,hj,rfl⟩|⟨j,rfl⟩
  · rw [j_H hi,j_H hj] at he; rw [Q_strict.injective he]
  · rw [j_H hi,j_E] at he; exact (notQV _ _ hi he).elim
  · rw [j_E,j_H hj] at he; exact (notQV _ _ hj he.symm).elim
  · rw [j_E,j_E] at he; rw [V_strict.injective he]
theorem valid_f : Valid f := by
  refine ⟨fun n hn => fpos hn,?_⟩
  intro m n hm hn he
  change f (J m)=f (J n) at he
  obtain ⟨i,hi,ei⟩ := J_hit hm
  obtain ⟨j,hj,ej⟩ := J_hit hn
  rw [← ei,← ej,f_H hi,f_H hj] at he
  exact J_inj hm hn (ei.symm.trans (he ▸ ej))
theorem source {j : ℕ} (hj : 0 < j) : ∃ i,0 < i ∧ i < H j ∧ J i=H j := by
  have h := (imageH (F_pos s j)).mp ⟨j,hj,rfl⟩
  obtain ⟨i,hi,he⟩ : ∃ i,0 < i ∧ J i=H j := by
    rcases h with ⟨i,hi,he⟩|⟨k,he⟩
    · exact ⟨H i,F_pos _ _,(j_H hi).trans he⟩
    · exact ⟨E k,F_pos _ _,(j_E k).trans he⟩
  have := fpos hi
  refine ⟨i,hi,?_,he⟩
  unfold J at he
  omega
theorem V_bound (k : ℕ) : V k ≤ E k + 2 := by
  rw [E_eq]
  have h : ((2*k+1:ℕ):ℝ)*d ≤ ((2*k:ℕ):ℝ)*d+2 := by
    push_cast; unfold d r; nlinarith [s2]
  have hh := Nat.floor_mono h
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num, Nat.floor_add_natCast (by positivity)] at hh
  unfold V F
  omega
theorem min_f {n : ℕ} (hn : 0 < n) {b : ℕ → ℕ} (vb : Valid b)
    (agree : ∀ i, 0 < i → i < n → b i=f i) : f n ≤ b n := by
  have jb (i : ℕ) (hi : 0 < i) (hin : i < n) : i+b i=J i := by rw [agree i hi hin]; rfl
  rcases casesHE hn with ⟨j,hj,he⟩|⟨k,he⟩
  · rw [← he, f_H hj]
    by_contra! h
    let t := b (H j)
    have ht : 0 < t := vb.1 _ (F_pos _ _)
    have htj : t < j := h
    obtain ⟨i,hi,hij,ei⟩ := source hj
    obtain ⟨l,hl,hlt,el⟩ := source ht
    have eij := (jb i hi (by omega)).trans ei
    have hltj := H_strict htj
    have ell := (jb l hl (by omega)).trans el
    have et : b (H t)=t := (agree (H t) (F_pos s t) (he ▸ hltj)).trans (f_H ht)
    have eq : l=i := vb.2 l i hl hi (by rw [ell,eij,et])
    have : H t=H j := el.symm.trans (eq ▸ ei)
    omega
  · rw [← he, f_E]
    by_contra! h
    have hv := vb.1 (E k) (F_pos _ _)
    have bd := V_bound k
    have step : b (E k)=1 := by omega
    obtain ⟨i,hi,ei⟩ := betweenQ (k:=k) (n:=E k+1) (by omega) (by omega)
    have hiE : H i ≠ E k := fun eq => (partH (F_pos _ _)).mp ⟨i,hi,rfl⟩ ⟨k,eq.symm⟩
    have aux : H i+i=E k+1 := ei
    have e1 := (jb (H i) (F_pos _ _) (by omega)).trans ((j_H hi).trans ei)
    have eq := vb.2 (H i) (E k) (F_pos _ _) (F_pos _ _) (by rw [e1,step])
    exact hiE eq
theorem agree_all {a : ℕ → ℕ} (lex : IsLexEarliest a) (n : ℕ) (hn : 0 < n) : a n=f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pre : ∀ i,0 < i → i < n → f i=a i := fun i hi hin => (ih i hin hi).symm
    let S := {v : ℕ | ∃ b, Valid b ∧ (∀ i,1 ≤ i → i < n → b i=a i) ∧ b n=v}
    have hf : f n ∈ S := ⟨f,valid_f,pre,rfl⟩
    change a n=f n
    rw [lex n hn]
    change sInf S=f n
    apply le_antisymm (Nat.sInf_le hf)
    obtain ⟨b,hb,hpre,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hf⟩)
    rw [← he]
    exact min_f hn hb (fun i hi hin => (hpre i hi hin).trans (pre i hi hin).symm)
end
end Wythoff

/- Floors for the two mex values and the isolated gaps between consecutive pairs. -/

namespace Wythoff
noncomputable section
def T (k : ℕ) : ℝ := (k:ℝ)*s+r
def P (k : ℕ) : ℕ := ⌊T k⌋₊
def L (k : ℕ) : ℕ := k+P k
def X (k : ℕ) : ℕ := L k+1
def Z (k : ℕ) : ℕ := k+X k+(X k+1)
def frac (k : ℕ) : ℝ := T k-P k
theorem Tpos (k : ℕ) : 0 ≤ T k := by unfold T r s; positivity
theorem Tirr (k : ℕ) : Irrational (T k) := by
  have h := irrational_sqrt_two.mul_ratCast (q := (k:ℚ)+1/2) (by positivity)
  push_cast at h
  convert h using 1; unfold T r s; ring
theorem frac_pos (k : ℕ) : 0 < frac k := by
  have h := Nat.floor_le (Tpos k)
  exact sub_pos.mpr (lt_of_le_of_ne h (Tirr k |>.ne_nat _).symm)
theorem frac_lt (k : ℕ) : frac k < 1 := by
  unfold frac P; linarith [Nat.lt_floor_add_one (T k)]
theorem P_decomp (k : ℕ) : (P k:ℝ)=(k:ℝ)*s+r-frac k := by unfold frac T; ring
theorem T_succ (k : ℕ) : T (k+1) = T k+s := by unfold T; push_cast; ring
theorem P_step (k : ℕ) : P k+1 ≤ P (k+1) ∧ P (k+1) ≤ P k+2 := by
  unfold P; rw [T_succ]
  constructor
  · rw [← Nat.floor_add_one (Tpos k)]
    exact Nat.floor_mono (by linarith [s1])
  · have := Nat.floor_mono (show T k+s ≤ T k+((2:ℕ):ℝ) by push_cast; linarith [s2])
    rwa [Nat.floor_add_natCast (Tpos k)] at this
theorem X_step (k : ℕ) : X k+2 ≤ X (k+1) ∧ X (k+1) ≤ X k+3 := by
  have := P_step k
  unfold X L; omega
theorem X_mono : StrictMono X := strictMono_nat_of_lt_succ fun i => by have := X_step i; omega
theorem Z_mono : StrictMono Z := by
  apply strictMono_nat_of_lt_succ
  intro k; have := X_step k; unfold Z; omega
theorem P_zero : P 0=0 := by
  unfold P; apply (Nat.floor_eq_iff (Tpos _)).2
  unfold T r
  push_cast
  constructor <;> linarith [s1,s2]
theorem X_zero : X 0=1 := by simp [X,L,P_zero]
theorem Z_zero : Z 0=3 := by simp [Z,X_zero]
theorem evalL (k : ℕ) :
    T (L k) = (P k:ℝ)+2*k+1-(s-1)*frac k := by
  unfold T L
  push_cast
  nth_rw 1 [P_decomp k]
  rw [P_decomp k]
  unfold r
  linear_combination ((k:ℝ)+1/2)*ss
theorem gap_special (k : ℕ) :
    X (L k)+2=Z k ∧ X (L k+1)=X (L k)+3 := by
  have hp := frac_pos k
  have hq := frac_lt k
  have hsmall : 0 < (s-1)*frac k := mul_pos (by linarith [s1]) hp
  have hbig : (s-1)*frac k < s-1 := by nlinarith [mul_lt_mul_of_pos_left hq (show 0<s-1 by linarith [s1])]
  have h₁ : P (L k) = P k+2*k := by
    apply (Nat.floor_eq_iff (Tpos _)).2
    rw [evalL]
    push_cast
    constructor <;> linarith [s2]
  have h₂ : P (L k+1) = P k+2*k+2 := by
    apply (Nat.floor_eq_iff (Tpos _)).2
    rw [T_succ,evalL]
    push_cast
    constructor <;> linarith [s2]
  unfold Z X
  simp only [L, h₁,h₂] at *
  omega
theorem L_floor (k : ℕ) : L k=⌊(1+s)*k+r⌋₊ := by
  rw [show (1+s)*(k:ℝ)+r=T k+k by unfold T; ring, Nat.floor_add_natCast (Tpos k)]
  unfold L P
  omega
theorem gap_only {g : ℕ} (hg : X (g+1)=X g+3) : ∃ k, L k=g := by
  have hP : P (g+1)=P g+2 := by unfold X L at hg; omega
  have hPg : g ≤ P g := by
    apply Nat.le_floor
    unfold T
    nlinarith [mul_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g) (sub_nonneg.mpr s1.le), (show 0 ≤ r by unfold r; linarith [s1])]
  let k := P g-g
  have hkg : (k:ℝ)=(P g:ℝ)-g := by dsimp [k]; exact Nat.cast_sub hPg
  have hi := Nat.lt_floor_add_one (T g)
  change T g < (P g:ℝ)+1 at hi
  have lo := (Nat.floor_le (Tpos (g+1))).lt_of_ne (Tirr _ |>.ne_nat _).symm
  change (P (g+1):ℝ) < T (g+1) at lo
  rw [hP,T_succ] at lo
  push_cast at lo
  have h₁ : (s-1)*(g:ℝ)+r < (k:ℝ)+1 := by rw [hkg]; unfold T at hi; linarith
  have h₂ : (k:ℝ)+1 < (s-1)*((g:ℝ)+1)+r := by rw [hkg]; unfold T at lo; linarith
  have hpos : 0<1+s := by linarith [s1]
  have inv : (1+s)*(s-1)=1 := by nlinarith [ss]
  have off : (1+s)*r=1+r := by linarith [sr,add_mul 1 s r,one_mul r]
  have m₁ := mul_lt_mul_of_pos_left h₁ hpos
  have m₂ := mul_lt_mul_of_pos_left h₂ hpos
  rw [mul_add,← mul_assoc,inv,one_mul,off,mul_add,mul_one] at m₁
  rw [mul_add _ _ r,← mul_assoc,inv,one_mul,off,mul_add,mul_one] at m₂
  refine ⟨k,?_⟩
  rw [L_floor]
  apply (Nat.floor_eq_iff (by positivity)).2
  constructor <;> unfold r at * <;> linarith
theorem V_num (k : ℕ) : V k = 2+2*k+P k := by
  unfold V F
  rw [show ((2*k+1:ℕ):ℝ)*d=T k+((2*k+1:ℕ):ℝ) by unfold T d r; push_cast; ring,
    Nat.floor_add_natCast (Tpos k)]
  unfold P; omega
theorem RV (k : ℕ) : R (V k)=X k := by
  have h : (V k:ℝ)*r - X k = r-1/2+(1-r)*frac k := by
    rw [V_num]; unfold X L; push_cast
    rw [P_decomp]
    unfold r
    linear_combination ((k:ℝ)/2+1/4)*ss
  have hpos := mul_pos (show 0<1-r by unfold r; linarith [s2]) (frac_pos k)
  have hlt := mul_lt_mul_of_pos_left (frac_lt k) (show 0<1-r by unfold r; linarith [s2])
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (V k:ℝ)*r)).2
  constructor <;> unfold r at * <;> linarith [s1]
theorem Z_eq (k : ℕ) : Z k=V k+R (V k) := by
  rw [RV,V_num]; unfold Z X L; omega
end
end Wythoff

/- The gap partition determines both positive mex operations in the original recursion. -/

namespace Wythoff
open OMA.S_oeis_a367467
noncomputable section
theorem in_row {m : ℕ} (hm : 0 < m) :
    ∃ i, m=X i ∨ m=X i+1 ∨ m=Z i := by
  have hex : ∃ i,m < X i := by
    refine ⟨m,?_⟩; unfold X L; omega
  have hhi := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => rw [h,X_zero] at hhi; omega
  | succ g =>
    rw [h] at hhi
    have hlo : X g ≤ m := by
      by_contra! hmg
      have := Nat.find_min' hex hmg
      omega
    have := X_step g
    by_cases ha : m=X g
    · exact ⟨g,Or.inl ha⟩
    by_cases hb : m=X g+1
    · exact ⟨g,Or.inr (Or.inl hb)⟩
    obtain ⟨k,hk⟩ := gap_only (g:=g) (by omega)
    have hz := (gap_special k).1
    rw [hk] at hz
    exact ⟨k,Or.inr (Or.inr (by omega))⟩
theorem far_X {i k : ℕ} (hi : i < k) : X i+1 < X k := by
  have := X_mono.monotone (show i+1 ≤ k by omega)
  have := X_step i
  omega
theorem avoidZ (i k : ℕ) : Z i ≠ X k ∧ Z i ≠ X k+1 := by
  have ⟨h,h'⟩ := gap_special i
  rcases le_or_gt k (L i) with hki|hki
  · have := X_mono.monotone hki; omega
  · have := X_mono.monotone (show L i+1 ≤ k by omega); omega
abbrev used (t : List (ℕ × ℕ × ℕ)) := t.flatMap fun x => [x.1,x.2.1,x.2.2]
abbrev row (k m : ℕ) := m=X k ∨ m=X k+1 ∨ m=Z k
theorem next_fresh {i k : ℕ} (hik : i < k) :
    ¬row i (X k) ∧ ¬row i (X k+1) := by
  have h := far_X hik
  have := avoidZ i k
  unfold row
  omega
theorem earlier {m k : ℕ} (hm : 0 < m) (hmk : m < X k) : ∃ i, i < k ∧ row i m := by
  obtain ⟨i,hi⟩ := in_row hm
  refine ⟨i,?_,hi⟩
  by_contra! hki
  have := X_mono.monotone hki
  unfold Z at hi
  omega
theorem mex_of (l : List ℕ) (v : ℕ) (hv : 0 < v) (hmiss : v ∉ l)
    (hall : ∀ m,0 < m → m < v → m ∈ l) : mex l=v := by
  let S := {m : ℕ | 0 < m ∧ m ∉ l}
  have h : v ∈ S := ⟨hv,hmiss⟩
  change sInf S=v
  apply le_antisymm (Nat.sInf_le h)
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨v,h⟩)
  by_contra! hlt
  exact hs.2 (hall _ hs.1 hlt)
theorem trip_spec (k : ℕ) :
    ((trip k).headD (0,0,0)).2.2 = Z k ∧
    ∀ m, m ∈ used (trip k) ↔ ∃ i, i ≤ k ∧ row i m := by
  induction k with
  | zero =>
    constructor
    · simp [trip,Z_zero]
    · intro m; simp [trip,used,row,X_zero,Z_zero]
  | succ k ih =>
    let l := used (trip k)
    let t := k+1
    have previous (m : ℕ) : m ∈ l ↔ ∃ i,i < t ∧ row i m := by
      simpa only [l,t,Nat.lt_succ_iff] using ih.2 m
    have hx : 0 < X t := by unfold X; omega
    have fresh : X t ∉ l ∧ X t+1 ∉ l := by
      constructor
      · intro h; obtain ⟨i,hi,hm⟩ := (previous _).mp h; exact (next_fresh hi).1 hm
      · intro h; obtain ⟨i,hi,hm⟩ := (previous _).mp h; exact (next_fresh hi).2 hm
    have mx : mex l=X t := mex_of _ _ hx fresh.1 fun m hm hmt => (previous _).mpr (earlier hm hmt)
    have my : mex (X t :: l)=X t+1 := by
      apply mex_of _ _ (by omega) (by simp [fresh.2])
      intro m hm hmt
      by_cases h : m=X t
      · simp [h]
      · exact List.mem_cons_of_mem _ ((previous _).mpr (earlier hm (by omega)))
    have form : trip (k+1) = (X t,X t+1,Z t)::trip k := by
      change (mex l,mex (mex l :: l),t + mex l + mex (mex l :: l)) :: trip k=_
      rw [mx,my]; rfl
    rw [form]
    constructor
    · rfl
    · intro m
      change m ∈ [X t,X t+1,Z t] ++ l ↔ ∃ i,i ≤ t ∧ row i m
      rw [List.mem_append,previous]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (h|⟨i,hi,hm⟩)
        · exact ⟨t,le_rfl,h⟩
        · exact ⟨i,hi.le,hm⟩
      · rintro ⟨i,hi,hm⟩
        rcases hi.lt_or_eq with hi|rfl
        · exact Or.inr ⟨i,hi,hm⟩
        · exact Or.inl hm
end
end Wythoff

open Wythoff OMA.S_oeis_a367467

theorem OMA.solution : type_of% @OMA.S_oeis_a367467.main := by
  intro a lex
  have hhit {n : ℕ} (h : Hits H n) : a n=R n := by
    obtain ⟨j,hj,rfl⟩ := h
    rw [agree_all lex _ (F_pos s j),f_H hj,R_H]
  have hE (k : ℕ) : a (c k)=V k-E k := by
    rw [c_eq,agree_all lex _ (F_pos e k),f_E]
  refine ⟨?_,?_,?_⟩
  · intro n hn hnE
    have h := (partH hn).2 (by rintro ⟨k,hk⟩; exact hnE k ((c_eq _).trans hk))
    rw [hhit h,floor_sum]
    omega
  · intro k
    rw [hE,U_eq,c_eq, Nat.cast_sub (E_lt_V k).le]
  · intro k
    have ht : a (c k)+c k = V k := by rw [hE,c_eq]; have := E_lt_V k; omega
    have hh : Hits H (V k) := (imageH (F_pos d _)).2 (Or.inr ⟨k,rfl⟩)
    have hz : C k=V k+R (V k) := (trip_spec k).1.trans (Z_eq k)
    refine ⟨?_,?_,?_⟩
    · rw [Nat.add_assoc,ht,hhit hh,hz,Nat.add_comm]
    · rw [ht,hz,floor_sum]; push_cast; rfl
    · rw [U_eq,Int.cast_natCast,hz,floor_sum]; push_cast; rfl
