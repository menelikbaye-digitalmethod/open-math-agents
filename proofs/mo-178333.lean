import OMAStatements.S_mo_178333

namespace IdemDecomposition

section Algebra

variable {S : Type*} [Ring S]

private theorem leftIdem {e : S} (he : e*e = e) (x : S) :
    (e+(1-e)*x*e)*(e+(1-e)*x*e) = e+(1-e)*x*e := by
  have hh (t : S) : e*(e*t) = e*t := by rw [← mul_assoc, he]
  noncomm_ring [he, hh]

private theorem rightIdem {e : S} (he : e*e = e) (x : S) :
    (e+e*x*(1-e))*(e+e*x*(1-e)) = e+e*x*(1-e) := by
  have hh (t : S) : e*(e*t) = e*t := by rw [← mul_assoc, he]
  noncomm_ring [he, hh]

private theorem commSplit {e : S} (he : e*e = e) (x : S) :
    ∃ u v : S, u*u=u ∧ v*v=v ∧ x*e-e*x = u-v := by
  exact ⟨_, _, leftIdem he x, rightIdem he x, by noncomm_ring⟩

private theorem telescope (j k p : S) (h : j*k=1-p) (t : ℕ) (a : S) :
    ∃ x y : S, a - k^t*a*j^t = x*k-k*x+y*p := by
  induction t generalizing a with
  | zero => exact ⟨0, 0, by simp⟩
  | succ t ih =>
    obtain ⟨x, y, e⟩ := ih (k*a*j)
    refine ⟨a*j+x, a+y, ?_⟩
    have step : a = (a*j)*k-k*(a*j)+a*p+k*a*j := by
      rw [mul_assoc a j k, h]
      noncomm_ring
    calc
      _ = (a*j*k-k*(a*j)+a*p) + (k*a*j - k^t*(k*a*j)*j^t) := by
        rw [pow_succ k, pow_succ' j]
        conv_lhs => lhs; rw [step]
        noncomm_ring
      _ = _ := by rw [e]; noncomm_ring

end Algebra

variable {R : Type*} [CommRing R] {n : ℕ}

private abbrev Mat (R : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) R

private def shift (r : ℕ) : Mat R n :=
  fun i j => if i.val+r=j.val then 1 else 0

private theorem shift_mul (r : ℕ) (b : Mat R n) (i j : Fin n) :
    ((shift r : Mat R n)*b) i j = if h : i.val+r<n then b ⟨i.val+r,h⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  split_ifs with h
  · let u : Fin n := ⟨i.val+r,h⟩
    rw [Finset.sum_eq_single u]
    · simp [shift,u]
    · intro w _ hw
      have ne : i.val+r ≠ w.val := fun e => hw (Fin.ext e.symm)
      simp [shift,ne]
    · simp
  · apply Finset.sum_eq_zero
    intro w _
    have ne : i.val+r ≠ w.val := by have := w.isLt; omega
    simp [shift,ne]

private theorem shift_pow (r : ℕ) : (shift 1 : Mat R n)^r = shift r := by
  induction r with
  | zero =>
    ext i j
    simp [shift, Matrix.one_apply, Fin.ext_iff]
  | succ r ih =>
    rw [pow_succ, ih]
    ext i j
    rw [shift_mul]
    unfold shift
    split_ifs <;> simp_all <;> omega

private theorem shift_vanish : (shift 1 : Mat R n)^n = 0 := by
  rw [shift_pow]
  ext i j
  have ne : i.val+n ≠ j.val := by have := j.isLt; omega
  simp [shift, ne]

private def select (v : Fin n → Prop) [DecidablePred v] : Mat R n :=
  Matrix.diagonal (fun i => if v i then 1 else 0)

private theorem select_idem (v : Fin n → Prop) [DecidablePred v] :
    (select v : Mat R n)*select v = select v := by
  ext i j
  simp only [select, Matrix.diagonal_mul, Matrix.diagonal_apply]
  split_ifs <;> simp_all

private theorem shift_pair :
    (shift 1 : Mat R (n+1))*(shift 1).transpose = 1-select (· = Fin.last n) := by
  ext i j
  rw [shift_mul]
  simp only [Matrix.transpose_apply, shift, Matrix.sub_apply, Matrix.one_apply,
    select, Matrix.diagonal_apply, Fin.ext_iff, Fin.val_last]
  have hi := i.isLt
  split_ifs <;> simp_all <;> omega

private theorem shift_diff :
    ∃ e f : Mat R n, e*e=e ∧ f*f=f ∧ (shift 1).transpose=e-f := by
  let d : Mat R n := select (fun i => i.val % 2 = 0)
  let k : Mat R n := (shift 1).transpose
  have hd : d*d=d := select_idem _
  have flip : k = d*k + k*d := by
    ext i j
    simp only [d,k,select,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.transpose_apply,shift]
    split_ifs <;> simp_all <;> omega
  have corner : d*k*d = 0 := by
    ext i j
    simp only [d,k,select,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply,
      Matrix.transpose_apply,shift]
    split_ifs <;> simp_all <;> omega
  refine ⟨_, _, leftIdem hd k, rightIdem hd (-k), ?_⟩
  change k = _
  conv_lhs => rw [flip]
  rw [mul_assoc] at corner
  noncomm_ring [corner]

private theorem last_corner (y : Mat R (n+1)) :
    let p : Mat R (n+1) := select (· = Fin.last n)
    p*y*p = (y (Fin.last n) (Fin.last n)) • p := by
  dsimp only
  ext i j
  simp only [select, Matrix.mul_diagonal,Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  split_ifs <;> simp_all

private theorem six (a : Mat R (n+1)) :
    ∃ c : Fin 6 → R, ∃ e : Fin 6 → Mat R (n+1),
      (∀ i, e i * e i = e i) ∧ a = ∑ i, c i • e i := by
  let j : Mat R (n+1) := shift 1
  let k := j.transpose
  let p : Mat R (n+1) := select (· = Fin.last n)
  obtain ⟨x, y, h⟩ := telescope j k p shift_pair (n+1) a
  have hnil : j^(n+1) = 0 := shift_vanish
  rw [hnil, mul_zero, sub_zero] at h
  obtain ⟨e,f,he,hf,hk⟩ := shift_diff (R:=R) (n:=n+1)
  change k=e-f at hk
  obtain ⟨u,v,hu,hv,ev⟩ := commSplit he x
  obtain ⟨w,z,hw,hz,ez⟩ := commSplit hf x
  let s := y (Fin.last n) (Fin.last n)
  have hp : p*p=p := select_idem _
  let q := p+(1-p)*y*p
  have hq : q*q=q := leftIdem hp y
  have hpyp : p*y*p=s • p := last_corner y
  have remn : y*p=q+(s-1) • p := by
    dsimp only [q]
    rw [sub_smul, one_smul, ← hpyp]
    noncomm_ring
  refine ⟨![1,-1,-1,1,1,s-1], ![u,v,w,z,q,p], ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · simp [Fin.sum_univ_succ]
    rw [h, hk, remn]
    calc
      _ = (x*e-e*x) - (x*f-f*x) + (q+(s-1) • p) := by noncomm_ring
      _ = _ := by rw [ev, ez]; abel

end IdemDecomposition

theorem OMA.solution : type_of% @OMA.S_mo_178333.main := by
  refine ⟨6, by decide, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact IdemDecomposition.six _
