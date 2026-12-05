import OMAStatements.S_mo_139960

namespace OMA.S_mo_139960
open Matrix Finset
open scoped ComplexOrder

private theorem window_transpose {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (K : ℝ) :
    window G K ↔ window G.transpose K := by
  have forward (A : Matrix (Fin m) (Fin m) ℂ) : window A K → window A.transpose K := by
    rintro ⟨hK,t,ht,lo,hi⟩
    exact ⟨hK,t,ht,by simpa using lo.transpose,by simpa using hi.transpose⟩
  exact ⟨forward G,fun h => by simpa using forward G.transpose h⟩

private def b {n : ℕ} (a : Fin n → ℕ) : ℤ := radix a
private def unit {n : ℕ} (a : Fin n → ℕ) : ℤ := b a ^ n
private def bit {n : ℕ} (P : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ P then 1 else 0

private theorem b_large {n : ℕ} (a : Fin n → ℕ) : 3 < b a := by
  have : 0 ≤ ∑ i,(a i:ℤ) := by positivity
  simp [b,radix]
  omega

private theorem budget {n : ℕ} (a : Fin n → ℕ) :
    2*(∑ i, (a i:ℤ)) + 2*n < b a ^ 2 := by
  have htotal : 0 ≤ (∑ i, (a i:ℤ)) := by positivity
  have hn : 0 ≤ (n:ℤ) := by positivity
  unfold b radix
  push_cast
  nlinarith [sq_nonneg (n+(∑ i,(a i:ℤ)))]

private theorem unit_pos {n : ℕ} (a : Fin n → ℕ) : 0 < unit a :=
  pow_pos (by linarith [b_large a]) _

private theorem large_sq {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    large a i ^ 2 = unit a^2 * b a^2 * (b a^2)^i.val := by
  change (b a^(n+i.val+1))^2 = _
  unfold unit
  have e : (b a^2)^i.val = (b a^i.val)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [e,pow_add,pow_add,pow_one]
  ring

private theorem mixed {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    large a i * small a i = (a i : ℤ)*unit a^2 := by
  change b a^(n+i.val+1) * ((a i:ℤ)*b a^(n-(i.val+1))) = _
  rw [mul_left_comm,← pow_add,show n+i.val+1+(n-(i.val+1)) = n*2 by omega,pow_mul]
  rfl

private theorem small_bounds {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    0 ≤ small a i ∧ small a i ≤ unit a := by
  have hb : 1 ≤ b a := by linarith [b_large a]
  have hai : a i ≤ ∑ j, a j := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  have hcast : (a i:ℤ) ≤ b a := by unfold b radix; exact_mod_cast (by omega : a i ≤ 4*(n+(∑ j,a j)+1))
  change 0 ≤ (a i:ℤ)*b a^(n-(i.val+1)) ∧ (a i:ℤ)*b a^(n-(i.val+1)) ≤ b a^n
  constructor
  · positivity
  · calc _ ≤ b a * b a^(n-(i.val+1)) := by gcongr
         _ = b a^(n-(i.val+1)+1) := by rw [pow_succ,mul_comm]
         _ ≤ b a^n := pow_le_pow_right₀ hb (by omega)

private theorem bit_sum {n : ℕ} (P : Finset (Fin n)) (w : Fin n → ℤ) :
    (∑ i, bit P i * w i) = ∑ i ∈ P, w i := by simp [bit,ite_mul]

private def energyX {n : ℕ} (a : Fin n → ℕ) (P M : Finset (Fin n)) : ℤ :=
  ∑ i, (bit P i*(large a i+small a i)^2 + bit M i*(large a i-small a i)^2)

private def energyY {n : ℕ} (a : Fin n → ℕ) (Y Z : Finset (Fin n)) : ℤ :=
  ∑ i, (bit Y i*(large a i)^2 + bit Z i*(small a i)^2)

private def pack {n : ℕ} (P M Y Z : Finset (Fin n)) : Finset (Rows n) :=
  (P.disjSum M).disjSum (Y.disjSum Z)

private theorem packed_gram {n : ℕ} (a : Fin n → ℕ) (P M Y Z : Finset (Fin n)) :
    selectedGram (encoded a) (pack P M Y Z) = Matrix.diagonal ![energyX a P M,energyY a Y Z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selectedGram,encoded,pack,Finset.sum_disjSum,energyX,energyY,
      Finset.sum_add_distrib,bit_sum,pow_two]

private def coefficient {n : ℕ} (P M Y : Finset (Fin n)) (i : Fin n) :=
  bit P i + bit M i - bit Y i

private def tags {n : ℕ} (a : Fin n → ℕ) (P M Y : Finset (Fin n)) : ℤ :=
  ∑ i, coefficient P M Y i*(b a^2)^i.val

private def residual {n : ℕ} (a : Fin n → ℕ) (P M Z : Finset (Fin n)) : ℤ :=
  ∑ i, (2*(bit P i-bit M i)*(a i:ℤ)*unit a^2 + coefficient P M Z i*small a i^2)

private theorem split_energy {n : ℕ} (a : Fin n → ℕ) (P M Y Z : Finset (Fin n)) :
    energyX a P M - energyY a Y Z = unit a^2*b a^2*tags a P M Y + residual a P M Z := by
  unfold energyX energyY tags residual
  rw [← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold coefficient
  linear_combination (bit P i+bit M i-bit Y i)*(large_sq a i) +
    2*(bit P i-bit M i)*(mixed a i)

private theorem coeff_bound {n : ℕ} (P M Y : Finset (Fin n)) (i : Fin n) :
    |coefficient P M Y i| ≤ 2 := by
  unfold coefficient bit
  split_ifs <;> decide

private theorem residual_bound {n : ℕ} (a : Fin n → ℕ) (P M Z : Finset (Fin n)) :
    |residual a P M Z| < unit a^2*b a^2 := by
  have hu := unit_pos a
  unfold residual
  calc
    _ ≤ ∑ i, |2*(bit P i-bit M i)*(a i:ℤ)*unit a^2 + coefficient P M Z i*small a i^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((2*(a i:ℤ)+2)*unit a^2) := by
      apply sum_le_sum
      intro i _
      obtain ⟨h₀,h₁⟩ := small_bounds a i
      have hdiff : |bit P i-bit M i| ≤ 1 := by unfold bit; split_ifs <;> decide
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),
        abs_of_nonneg (Int.natCast_nonneg (a i)),abs_of_nonneg (sq_nonneg (unit a)),
        abs_of_nonneg (sq_nonneg (small a i))]
      have hsmall : small a i^2 ≤ unit a^2 := by nlinarith [mul_self_le_mul_self h₀ h₁]
      have hcoeff := coeff_bound P M Z i
      calc _ ≤ 2*1*(a i:ℤ)*unit a^2 + 2*unit a^2 := by
              gcongr
           _ = _ := by ring
    _ = (2*(∑ i,(a i:ℤ))+2*n)*unit a^2 := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum]
      simp [mul_comm]
    _ < unit a^2*b a^2 := by rw [mul_comm (unit a^2)]; gcongr; exact budget a

private theorem tiny_multiple {d x : ℤ} (hd : d ∣ x) (hx : |x| < d) : x = 0 := by
  by_contra h
  have habs : d ∣ |x| := by
    rcases le_or_gt 0 x with hp|hn
    · rwa [abs_of_nonneg hp]
    · simpa [abs_of_neg hn] using hd
  have hp := Int.le_of_dvd (abs_pos.mpr h) habs
  omega

private theorem digits_zero {d : ℤ} (hd : 2 < d) {n : ℕ} (v : Fin n → ℤ)
    (bound : ∀ i, |v i| ≤ 2) (eqn : ∑ i, v i*d^i.val = 0) : ∀ i, v i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let t := ∑ i : Fin n, v i.succ*d^i.val
    have split : v 0+d*t=0 := by
      rw [Fin.sum_univ_succ] at eqn
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ] at eqn
      unfold t
      rw [Finset.mul_sum]
      convert eqn using 2
      apply sum_congr rfl
      intro i _
      ring
    have hz : v 0=0 := tiny_multiple ⟨-t,by linarith⟩ (lt_of_le_of_lt (bound 0) hd)
    have ht : t=0 := by rw [hz,zero_add] at split; exact (mul_eq_zero.mp split).resolve_left (by omega)
    exact Fin.cases hz (ih (fun i => v i.succ) (fun i => bound i.succ) ht)

private theorem forced_digits {n : ℕ} (a : Fin n → ℕ) (P M Y Z : Finset (Fin n))
    (equal : energyX a P M = energyY a Y Z) : ∀ i, coefficient P M Y i=0 := by
  have eqn := split_energy a P M Y Z
  rw [equal,sub_self] at eqn
  have div : unit a^2*b a^2 ∣ residual a P M Z :=
    ⟨-tags a P M Y,by linarith only [eqn]⟩
  have hz := tiny_multiple div (residual_bound a P M Z)
  rw [hz,add_zero,eq_comm] at eqn
  have nz : unit a^2*b a^2 ≠ 0 := by have := unit_pos a; have := b_large a; positivity
  have htag := (mul_eq_zero.mp eqn).resolve_left nz
  exact digits_zero (by nlinarith [b_large a]) (coefficient P M Y) (coeff_bound P M Y) htag

private theorem all_rows {n : ℕ} (P M Y Z : Finset (Fin n))
    (hc : (pack P M Y Z).card = 3*n) (forced : ∀ i, coefficient P M Y i=0) :
    Y = univ ∧ Z = univ ∧ M = Pᶜ := by
  have counts := congrArg (fun f : Fin n → ℤ => ∑ i, f i) (funext forced)
  have card_bit (W : Finset (Fin n)) : (∑ i, bit W i) = (W.card:ℤ) := by
    simpa using bit_sum W (fun _ => 1)
  simp only [coefficient,Finset.sum_sub_distrib,Finset.sum_add_distrib,card_bit,Finset.sum_const_zero] at counts
  simp only [pack,card_disjSum] at hc
  have ybound : Y.card ≤ n := by simpa using Y.card_le_univ
  have zbound : Z.card ≤ n := by simpa using Z.card_le_univ
  have yfull : Y = univ := eq_univ_of_card _ (by simpa using (show Y.card=n by omega))
  have zfull : Z = univ := eq_univ_of_card _ (by simpa using (show Z.card=n by omega))
  refine ⟨yfull,zfull,?_⟩
  ext i
  have h := forced i
  simp [coefficient,bit,yfull] at h
  by_cases p : i ∈ P <;> by_cases m : i ∈ M <;> simp_all

private theorem signed_energy {n : ℕ} (a : Fin n → ℕ) (P : Finset (Fin n)) :
    energyX a P Pᶜ - energyY a univ univ =
      2*unit a^2*(2*(∑ i ∈ P,(a i:ℤ))-(∑ i,(a i:ℤ))) := by
  rw [← bit_sum P (fun i => (a i:ℤ))]
  unfold energyX energyY
  rw [← sum_sub_distrib,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P
  · simp [bit,hi]; linear_combination 2*(mixed a i)
  · simp [bit,hi]; linear_combination -2*(mixed a i)

private theorem positive_energy {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) : 0 < energyY a univ univ := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold energyY
  apply Finset.sum_pos
  · intro i _
    have hl : 0 < large a i := by
      change 0 < b a ^ (n+i.val+1)
      exact pow_pos (by linarith [b_large a]) _
    simp [bit]
    positivity
  · exact univ_nonempty

private theorem hardness {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) :
    (∃ P : Finset (Fin n), 2*(∑ i ∈ P, a i) = ∑ i, a i) ↔
      ∃ S : Finset (Rows n), S.card = 3*n ∧ ∃ c : ℤ, 0 < c ∧
        selectedGram (encoded a) S = c • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  constructor
  · rintro ⟨P,hp⟩
    have hpi : 2*(∑ i ∈ P,(a i:ℤ)) = ∑ i,(a i:ℤ) := by exact_mod_cast hp
    have he := signed_energy a P
    rw [hpi,sub_self,mul_zero,sub_eq_zero] at he
    refine ⟨pack P Pᶜ univ univ, ?_,energyY a univ univ,positive_energy hn a,?_⟩
    · simp [pack,Finset.card_compl]; have := P.card_le_univ; simp at this; omega
    · rw [packed_gram,he]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨S,hcard,c,_,hgram⟩
    let P := S.toLeft.toLeft
    let M := S.toLeft.toRight
    let Y := S.toRight.toLeft
    let Z := S.toRight.toRight
    have hpack : pack P M Y Z = S := by simp [pack,P,M,Y,Z,Finset.toLeft_disjSum_toRight]
    rw [← hpack] at hcard hgram
    rw [packed_gram] at hgram
    have hx := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B 0 0) hgram
    have hy := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B 1 1) hgram
    simp at hx hy
    have eqn := hx.trans hy.symm
    obtain ⟨y,z,m⟩ := all_rows P M Y Z hcard (forced_digits a P M Y Z eqn)
    rw [y,z,m] at eqn
    have hs := signed_energy a P
    rw [eqn,sub_self,eq_comm] at hs
    have hp := (mul_eq_zero.mp hs).resolve_left (by have := unit_pos a; positivity)
    refine ⟨P,?_⟩
    exact_mod_cast sub_eq_zero.mp hp

private theorem magnitude {n : ℕ} (a : Fin n → ℕ) (i : Rows n) (j : Fin 2) :
    |encoded a i j| ≤ 2*(radix a:ℤ)^(2*n) := by
  have hb : 1 ≤ b a := by linarith [b_large a]
  have hlarge (k : Fin n) : 0 ≤ large a k ∧ large a k ≤ b a^(2*n) :=
    ⟨pow_nonneg (by linarith) _,pow_le_pow_right₀ hb (by omega)⟩
  have hsmall (k : Fin n) : 0 ≤ small a k ∧ small a k ≤ b a^(2*n) :=
    ⟨(small_bounds a k).1,(small_bounds a k).2.trans (pow_le_pow_right₀ hb (by omega))⟩
  change |encoded a i j| ≤ 2*b a^(2*n)
  rcases i with (i|i)|(i|i) <;> fin_cases j <;> simp [encoded] <;>
    first | apply abs_le.mpr; constructor <;> linarith [(hlarge i).1,(hlarge i).2,(hsmall i).1,(hsmall i).2]
          | linarith [(hlarge i).1,(hlarge i).2,(hsmall i).1,(hsmall i).2]

open scoped MatrixOrder in
private theorem window_one {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) :
    window G 1 ↔ ∃ t : ℝ, 0 < t ∧ G=(t:ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  constructor
  · rintro ⟨_,t,ht,lo,hi⟩
    refine ⟨t,ht,le_antisymm ?_ (Matrix.le_iff.mpr lo)⟩
    apply Matrix.le_iff.mpr
    simpa using hi
  · rintro ⟨t,ht,rfl⟩
    refine ⟨zero_le_one,t,ht,?_,?_⟩ <;> simp [Matrix.PosSemidef.zero]

private theorem gram_complex {ι : Type*} (A : Matrix ι (Fin 2) ℤ) (S : Finset ι) :
    selectedComplexGram A S = (selectedGram A S).map (Int.castRingHom ℂ) := by
  ext i j
  simp [selectedComplexGram,selectedGram,Matrix.mul_apply]
  exact Finset.sum_attach _ (fun t => (A t i:ℂ)*(A t j:ℂ))

private theorem integer_window {ι : Type*} (A : Matrix ι (Fin 2) ℤ) (S : Finset ι) :
    (∃ c : ℤ, 0 < c ∧ selectedGram A S=c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ↔
      window (selectedComplexGram A S) 1 := by
  rw [window_one,gram_complex]
  let G := selectedGram A S
  change (∃ c : ℤ, 0 < c ∧ G=c • 1) ↔
    ∃ t : ℝ, 0<t ∧ G.map (Int.castRingHom ℂ) = (t:ℂ) • 1
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨c,by exact_mod_cast hc,?_⟩
    rw [he]
    ext i j
    change (((c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j:ℤ):ℂ) =
      ((c:ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    rw [Matrix.smul_apply]
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  · rintro ⟨t,ht,he⟩
    have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) he
    simp at h₀
    refine ⟨G 0 0,by exact_mod_cast (show 0 < (G 0 0:ℝ) by linarith),?_⟩
    ext i j
    rw [Matrix.smul_apply]
    by_cases eq : i=j
    · subst j
      have hdiag : (G i i:ℝ)=t := by
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i i).re) he
      simpa using (show G i i = G 0 0 by exact_mod_cast hdiag.trans h₀.symm)
    · have hz : (G i j:ℝ)=0 := by
        simpa [Matrix.one_apply,eq] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i j).re) he
      simpa [Matrix.one_apply,eq] using (show G i j = 0 by exact_mod_cast hz)

end OMA.S_mo_139960

open OMA.S_mo_139960 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_139960.main := by
  refine ⟨?_,?_,fun a i j => magnitude a i j⟩
  · intro L M A K
    have eqn : (A.conjTranspose*A).transpose = A.transpose*A.transpose.conjTranspose := by
      rw [Matrix.transpose_mul]
      rfl
    exact eqn ▸ window_transpose (A.conjTranspose*A) K
  · intro n hn a
    rw [hardness hn a]
    exact exists_congr fun S => and_congr_right' (integer_window _ S)
