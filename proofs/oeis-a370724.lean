import OMAStatements.S_oeis_a370724

namespace FibMechanical

def morph (xs : List ℤ) : List ℤ :=
  xs.flatMap fun b => if b = 0 then [0,1] else [0]

theorem morph_append (xs ys : List ℤ) : morph (xs ++ ys) = morph xs ++ morph ys := by
  simp [morph]

def code (q p a : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => if a+p < q then 0 :: code q p (a+p) n
    else 1 :: code q p (a+p-q) n

theorem length_code (q p a n : ℕ) : (code q p a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [code]
    split <;> simp [ih]

theorem morph_code (q p : ℕ) (hp : p ≤ q) (a n : ℕ) (ha : a < q) :
    morph (code q p a n) =
    code (q+(q-p)) (q-p) (q-1-a) (morph (code q p a n)).length := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    by_cases h : a+p < q
    · rw [code, if_pos h]
      change 0 :: 1 :: morph (code q p (a+p) n) =
        code _ _ _ ((morph (code q p (a+p) n)).length+1+1)
      rw [code, if_pos (by omega), code, if_neg (by omega)]
      have ex : q-1-a+(q-p)+(q-p)-(q+(q-p)) = q-1-(a+p) := by omega
      rw [ex, ← ih (a+p) h]
    · rw [code, if_neg h]
      change 0 :: morph (code q p (a+p-q) n) =
        code _ _ _ ((morph (code q p (a+p-q) n)).length+1)
      rw [code, if_pos (by omega)]
      have ex : q-1-a+(q-p) = q-1-(a+p-q) := by omega
      rw [ex, ← ih (a+p-q) (by omega)]

theorem count_bounds (q p : ℕ) (hp : p ≤ q) (a n : ℕ) (ha : a < q) :
    q * (code q p a n).count 1 ≤ a+n*p ∧
    a+n*p < q * ((code q p a n).count 1+1) := by
  induction n generalizing a with
  | zero => simpa [code] using ha
  | succ n ih =>
    by_cases h : a+p < q
    · have e := ih (a+p) h
      simp only [code, if_pos h, List.count_cons, Nat.succ_mul, Nat.mul_add_one] at *
      simpa [add_assoc, add_comm, add_left_comm] using e
    · have e := ih (a+p-q) (by omega)
      simp [code, h, Nat.succ_mul, Nat.mul_add]
      simp only [Nat.mul_add_one] at e
      omega

theorem full_ones (q p a : ℕ) (hp : p ≤ q) (ha : a < q) : (code q p a q).count 1 = p := by
  obtain ⟨l,u⟩ := count_bounds q p hp a q ha
  by_contra h
  rcases lt_or_gt_of_ne h with lo | hi
  · have t := Nat.mul_le_mul_left q lo
    change q*((code q p a q).count 1+1) ≤ q*p at t
    omega
  · have t := Nat.mul_le_mul_left q hi
    simp only [Nat.mul_succ] at t
    omega

theorem morph_length (q p a n : ℕ) :
    (morph (code q p a n)).length + (code q p a n).count 1 = n+n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    by_cases h : a+p < q
    · have e := ih (a+p)
      simp [code, h, morph] at *
      omega
    · have e := ih (a+p-q)
      simp [code, h, morph] at *
      omega

structure IsMechanical (w : List ℤ) (q p : ℕ) : Prop where
  positive : 0 < q
  bounded : p ≤ q
  coprime : Nat.Coprime p q
  coding : ∃ a < q, w = code q p a q

theorem morph_mechanical {w q p} (hw : IsMechanical w q p) :
    IsMechanical (morph w) (q+(q-p)) (q-p) := by
  obtain ⟨hq,hp,hcop,a,ha,rfl⟩ := hw
  refine ⟨by omega,by omega,(Nat.coprime_add_self_right).mpr ((Nat.coprime_self_sub_left hp).mpr hcop),q-1-a,by omega,?_⟩
  have e := morph_length q p a q
  rw [full_ones q p a hp ha] at e
  have l : (morph (code q p a q)).length = q+(q-p) := by omega
  simpa only [l] using morph_code q p hp a q ha

end FibMechanical

namespace FibPrefixes
open OMA.S_oeis_a370724 FibMechanical

theorem image_words : ∀ j : ℕ, morph (words (j+1)) = words (j+2)
  | 0 => rfl
  | 1 => rfl
  | j+2 => by
    change morph (words (j+2) ++ words (j+1)) = words (j+3) ++ words (j+2)
    rw [morph_append, image_words (j+1), image_words j]

def lucasWord (j : ℕ) : List ℤ := (words (j+3) ++ words (j+2)) ++ words (j+2)

theorem image_lucasWord (j : ℕ) : morph (lucasWord j) = lucasWord (j+1) := by
  simp only [lucasWord, morph_append, image_words (j+2), image_words (j+1)]

theorem fib_mechanical (j : ℕ) : IsMechanical (words (j+2)) (Nat.fib (j+2)) (Nat.fib j) := by
  induction j with
  | zero => exact ⟨by decide,by decide,by decide,0,by decide,rfl⟩
  | succ j ih =>
    have image := morph_mechanical ih
    rw [image_words (j+1)] at image
    have p : Nat.fib (j+2) - Nat.fib j = Nat.fib (j+1) := by rw [Nat.fib_add_two]; omega
    have q : Nat.fib (j+2) + Nat.fib (j+1) = Nat.fib (j+3) := by
      rw [show Nat.fib (j+3) = Nat.fib (j+1)+Nat.fib (j+2) from Nat.fib_add_two,add_comm]
    simpa only [p,q] using image

theorem luc_mechanical (j : ℕ) : IsMechanical (lucasWord j) (luc (j+3)) (luc (j+1)) := by
  induction j with
  | zero => exact ⟨by decide,by decide,by decide,2,by decide,rfl⟩
  | succ j ih =>
    have image := morph_mechanical ih
    rw [image_lucasWord] at image
    have p : luc (j+3) - luc (j+1) = luc (j+2) := by
      rw [show luc (j+3) = luc (j+2)+luc (j+1) from rfl]; omega
    have q : luc (j+3) + luc (j+2) = luc (j+4) := rfl
    simpa only [p,q] using image

theorem nested (j k : ℕ) : ∃ tail, words (j+2+k) = words (j+2) ++ tail := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t ++ words (j+1+k),?_⟩
    have eq : words (j+2+(k+1)) = words (j+2+k) ++ words (j+1+k) := by
      rw [show j+2+(k+1)=j+k+3 by omega,show j+2+k=j+k+2 by omega,
        show j+1+k=j+k+1 by omega]
      rfl
    rw [eq,ht,List.append_assoc]

theorem nested_of_le (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ tail, words n = words m ++ tail := by
  obtain ⟨j,hj⟩ : ∃ j, m = j+2 := ⟨m-2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k, n=m+k := ⟨n-m,by omega⟩
  simpa [hk,hj] using nested j k

theorem fib_large (j : ℕ) : j ≤ Nat.fib (j+2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := Nat.fib_lt_fib_succ (n:=j+2) (by omega)
    change j+1 ≤ Nat.fib (j+2+1)
    omega

theorem luc_positive : ∀ n : ℕ, 0 < luc n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by rw [luc]; have := luc_positive n; omega

theorem luc_large (j : ℕ) : j+2 ≤ luc (j+3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : luc (j+4) = luc (j+3)+luc (j+2) := rfl
    have pos := luc_positive (j+2)
    change j+1+2 ≤ luc (j+4)
    omega

theorem fib_prefix (j : ℕ) : ∃ t, words (Nat.fib (j+2)+3) = words (j+2) ++ t :=
  nested_of_le _ _ (by omega) (by have := fib_large j; omega)

theorem luc_prefix (j : ℕ) : ∃ t, words (luc (j+3)+3) = lucasWord j ++ t := by
  obtain ⟨t,ht⟩ := nested_of_le (j+5) (luc (j+3)+3) (by omega) (by have := luc_large j; omega)
  refine ⟨words (j+1) ++ t,?_⟩
  rw [ht]
  change ((words (j+3) ++ words (j+2)) ++ (words (j+2) ++ words (j+1))) ++ t =
    ((words (j+3) ++ words (j+2)) ++ words (j+2)) ++ (words (j+1) ++ t)
  simp [List.append_assoc]

end FibPrefixes

namespace FibDet

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def geometric (S : Matrix ι ι ℤ) (n : ℕ) : Matrix ι ι ℤ :=
  ∑ i ∈ Finset.range n, S^i

theorem geo_zero (S : Matrix ι ι ℤ) : geometric S 0 = 0 := by simp [geometric]

theorem geo_succ (S : Matrix ι ι ℤ) (n : ℕ) :
    geometric S (n+1) = geometric S n + S^n := Finset.sum_range_succ _ _

theorem geo_add (S : Matrix ι ι ℤ) (n k : ℕ) :
    geometric S (n+k) = geometric S n + S^n * geometric S k := by
  induction k with
  | zero => simp [geo_zero]
  | succ k ih => rw [Nat.add_succ, geo_succ, ih, geo_succ S k, mul_add, pow_add, add_assoc]

theorem geo_product (S : Matrix ι ι ℤ) (p r : ℕ) :
    geometric (S^p) r * geometric S p = geometric S (p*r) := by
  induction r with
  | zero => simp [geo_zero]
  | succ r ih => rw [geo_succ, add_mul, ih, Nat.mul_succ, geo_add, pow_mul]

def ones : Matrix ι ι ℤ := fun _ _ => 1

theorem det_ones_update (t : ℤ) :
    (1 + t • (ones : Matrix ι ι ℤ)).det = 1 + t * Fintype.card ι := by
  let U : Matrix ι Unit ℤ := fun _ _ => t
  let V : Matrix Unit ι ℤ := fun _ _ => 1
  have huv : U * V = t • (ones : Matrix ι ι ℤ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [U,V,ones]
  rw [← huv, Matrix.det_one_add_mul_comm, Matrix.det_eq_elem_of_subsingleton _ ()]
  simp only [Matrix.add_apply,Matrix.mul_apply]
  simp [U,V,mul_comm]

theorem rowsum_dvd (i : ι) (A : Matrix ι ι ℤ) (k : ℤ)
    (h : A *ᵥ (fun _ => 1) = fun _ => k) : k ∣ A.det := by
  let v : ι → ℤ := fun _ => 1
  have h' : A *ᵥ v = k • v := by
    change A *ᵥ (fun _ => 1) = _
    rw [h]
    funext j
    change k = k * 1
    simp
  have e := congrArg (fun b : ι → ℤ => A.adjugate *ᵥ b) h'
  change A.adjugate *ᵥ A *ᵥ v = A.adjugate *ᵥ (k • v) at e
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at e
  exact ⟨(A.adjugate *ᵥ v) i, by simpa [v,Pi.smul_apply] using congrFun e i⟩

theorem geo_period (S : Matrix ι ι ℤ) (q t : ℕ)
    (period : S^q = 1) (cycle : geometric S q = ones) :
    geometric S (q*t+1) = 1 + (t : ℤ) • ones := by
  rw [geo_succ, ← geo_product, cycle, pow_mul, period]
  simp [geometric, add_comm]

theorem factors {p r d e : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hd : p ∣ d) (he : r ∣ e) (prod : d*e = p*r) : d = p := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,rfl⟩ := he
  have eq : p*r*(a*b) = p*r*1 := calc
    _ = p*a*(r*b) := by ring
    _ = _ := by simpa using prod
  have unit := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hr) eq
  have ha : a = 1 := Nat.dvd_one.mp ⟨b,unit.symm⟩
  simp [ha]

end FibDet

namespace FibShift

open Matrix FibDet
variable {q : ℕ} [NeZero q]
abbrev Sq (q : ℕ) := Matrix (ZMod q) (ZMod q) ℤ

def shift (a : ZMod q) : Sq q := fun i j => if j = i+a then 1 else 0

omit [NeZero q] in theorem shift_zero : shift (0 : ZMod q) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply,eq_comm]

theorem shift_add (a b : ZMod q) : shift a * shift b = shift (a+b) := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i+a)]
  · simp [shift, add_assoc]
  · intro k _ hk
    simp [shift,hk]
  · simp

theorem shift_pow (a : ZMod q) (n : ℕ) : shift a ^ n = shift ((n:ZMod q)*a) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [pow_succ, ih, shift_add]; congr 1; push_cast; ring

theorem shift_row (a : ZMod q) : shift a *ᵥ (fun _ => (1:ℤ)) = fun _ => 1 := by
  funext i
  simp [Matrix.mulVec, dotProduct, shift]

theorem geo_row (a : ZMod q) (n : ℕ) :
    geometric (shift a) n *ᵥ (fun _ => (1:ℤ)) = fun _ => (n:ℤ) := by
  induction n with
  | zero => simp [geo_zero]; rfl
  | succ n ih =>
    rw [geo_succ, Matrix.add_mulVec, ih, shift_pow, shift_row]
    funext i
    simp

theorem geo_entry (p : ℕ) (hp : p ≤ q) (i j : ZMod q) :
    geometric (shift 1) p i j = if (j-i).val < p then 1 else 0 := by
  simp only [geometric, Matrix.sum_apply, shift_pow, mul_one, shift]
  calc
    _ = ∑ k ∈ Finset.range p, (if k=(j-i).val then (1:ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      have lt : k < q := lt_of_lt_of_le (Finset.mem_range.mp hk) hp
      have h : j = i+(k:ZMod q) ↔ k=(j-i).val := by
        constructor
        · intro e
          have ex : j-i = (k:ZMod q) := by rw [e]; abel
          rw [ex,ZMod.val_cast_of_lt lt]
        · intro e
          rw [e,ZMod.natCast_zmod_val]
          abel
      simp only [h]
    _ = _ := by simp

theorem full_cycle : geometric (shift (1:ZMod q)) q = ones := by
  ext i j
  simp [geo_entry _ le_rfl, ZMod.val_lt,ones]

theorem period : shift (1:ZMod q) ^ q = 1 := by simp [shift_pow,shift_zero]

theorem abs_dvd {k : ℕ} {d : ℤ} (h : (k:ℤ) ∣ d) : k ∣ d.natAbs := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨v.natAbs, by simp [Int.natAbs_mul]⟩

theorem det_geo (p : ℕ) (hp : p ≤ q) (hc : Nat.Coprime p q) :
    (geometric (shift (1:ZMod q)) p).det.natAbs = p := by
  by_cases hz : p=0
  · subst p; simp [geo_zero]
  by_cases ho : p=1
  · subst p; simp [geometric]
  have hq : 1 < q := by omega
  let S := shift (1:ZMod q)
  let r := ((p:ZMod q)⁻¹).val
  have inv : ((p*r:ℕ):ZMod q) = 1 := by simpa [r] using ZMod.mul_val_inv hc
  have mod1 : (p*r)%q=1 := by
    calc
      _ = (((p*r:ℕ):ZMod q)).val := (ZMod.val_natCast _ _).symm
      _ = ((1:ℕ):ZMod q).val := by rw [inv]; simp
      _ = 1 := ZMod.val_cast_of_lt hq
  have hr : 0 < r := by
    by_contra! e
    have zero : r=0 := by omega
    rw [zero,Nat.mul_zero,Nat.zero_mod] at mod1
    contradiction
  let t := (p*r)/q
  have divide : p*r = q*t+1 := by
    have e := Nat.mod_add_div (p*r) q
    rw [mod1] at e
    change p*r=q*((p*r)/q)+1
    omega
  let A := geometric S p
  let B := geometric (S^p) r
  have product : B*A=1+(t:ℤ) • ones := by
    rw [show B*A=geometric S (p*r) from geo_product S p r, divide]
    exact geo_period S q t period full_cycle
  have da : p ∣ A.det.natAbs := abs_dvd (rowsum_dvd (0:ZMod q) A p (geo_row 1 p))
  have db : r ∣ B.det.natAbs := by
    apply abs_dvd (rowsum_dvd (0:ZMod q) B r ?_)
    dsimp [B,S]
    rw [shift_pow]
    exact geo_row _ _
  apply factors (by omega : 0<p) hr da db
  have d := congrArg Matrix.det product
  rw [Matrix.det_mul,det_ones_update,ZMod.card] at d
  have d' : A.det*B.det=(p*r:ℕ) := by
    rw [mul_comm,d,divide]
    push_cast
    ring
  simpa [Int.natAbs_mul] using congrArg Int.natAbs d'

end FibShift

namespace FibDigits
open FibMechanical

theorem code_succ (q p a n : ℕ) (hp : p ≤ q) (ha : a < q) :
    code q p a (n+1) = (if a+p<q then (0:ℤ) else 1) :: code q p ((a+p)%q) n := by
  by_cases h : a+p<q
  · simp [code,h,Nat.mod_eq_of_lt h]
  · have h' : (a+p)%q = a+p-q := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp [code,h,h']

theorem digit (q p : ℕ) (hp : p ≤ q) (a n i : ℕ) (ha : a < q) (hi : i < n) :
    (code q p a n)[i]? = some (if (a+i*p)%q+p < q then (0:ℤ) else 1) := by
  induction i generalizing a n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    simp [code_succ _ _ _ _ hp ha,Nat.mod_eq_of_lt ha]
  | succ i ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [code_succ _ _ _ _ hp ha, List.getElem?_cons_succ]
    rw [ih _ _ (Nat.mod_lt _ (by omega)) (by omega),Nat.mod_add_mod]
    have eq : a+p+i*p = a+(i+1)*p := by rw [Nat.succ_mul]; omega
    rw [eq]

theorem carry (q p x : ℕ) (hp : p ≤ q) (hx : x < q) :
    (if x+p<q then (0:ℤ) else 1) = (if (x+p)%q<p then 1 else 0) := by
  by_cases h : x+p<q
  · simp [h,Nat.mod_eq_of_lt h]
  · have e : (x+p)%q = x+p-q := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp [h,e,show x+p-q<p by omega]

theorem digit_mod (q p : ℕ) (hp : p ≤ q) (a n i : ℕ) (ha : a < q) (hi : i < n) :
    (code q p a n)[i]? = some (if (a+i*p+p)%q < p then (1:ℤ) else 0) := by
  rw [digit q p hp a n i ha hi,carry _ _ _ hp (Nat.mod_lt _ (by omega)),Nat.mod_add_mod]

end FibDigits

namespace FibResult
open OMA.S_oeis_a370724 FibMechanical FibPrefixes FibDigits FibDet FibShift

def finZ (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i := i.val
  invFun x := ⟨x.val,ZMod.val_lt _⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

def translateNeg {q : ℕ} (v : ZMod q) : ZMod q ≃ ZMod q where
  toFun x := -(v+x)
  invFun x := -x-v
  left_inv x := by change -(-(v+x))-v=x; ring
  right_inv x := by change -(v+(-x-v))=x; ring

theorem prefix_det {w q p} (hw : IsMechanical w q p)
    (ht : ∃ t, words (q+3)=w++t) : (mat q).det.natAbs=p := by
  obtain ⟨hq,hp,hcop,a,ha,rfl⟩ := hw
  obtain ⟨t,ht⟩ := ht
  let : NeZero q := ⟨by omega⟩
  let col := (finZ q).trans (ZMod.unitOfCoprime p hcop).mulLeft
  let row := col.trans (translateNeg ((a:ZMod q)+p))
  let G := geometric (shift (1:ZMod q)) p
  have entries : mat q = G.submatrix row col := by
    ext i j
    let k := (i.val+j.val)%q
    have hk : k<q := Nat.mod_lt _ hq
    have eq : ((a+k*p+p:ℕ):ZMod q) = col j-row i := by
      change _ = (p:ZMod q)*(j.val:ZMod q) - (-((a:ZMod q)+p+(p:ZMod q)*(i.val:ZMod q)))
      simp only [k,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod]
      ring
    have ev : (a+k*p+p)%q = (col j-row i).val := by rw [← eq,ZMod.val_natCast]
    change ((words (q+3))[k]?).getD 0 = G (row i) (col j)
    rw [ht,List.getElem?_append_left (by simpa [length_code] using hk),
      digit_mod q p hp a q k ha hk,show G (row i) (col j) = _ from geo_entry p hp _ _,ev]
    rfl
  have det := Matrix.abs_det_submatrix_equiv_equiv row col G
  rw [← entries,Int.abs_eq_natAbs,Int.abs_eq_natAbs] at det
  exact (Int.ofNat_inj.mp det).trans (det_geo p hp hcop)

theorem result : type_of% @OMA.S_oeis_a370724.main := by
  constructor
  · intro j hj
    obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
    simpa using prefix_det (fib_mechanical k) (fib_prefix k)
  · intro j hj
    obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
    simpa using prefix_det (luc_mechanical k) (luc_prefix k)

end FibResult

theorem OMA.solution : type_of% @OMA.S_oeis_a370724.main := FibResult.result
