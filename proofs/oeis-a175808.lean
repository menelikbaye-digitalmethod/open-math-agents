import OMAStatements.S_oeis_a175808
import Mathlib

/-! STATUS: NEW. Liangzhou Chen's limsup conjecture (OEIS A175808, August 2026).
Choose a binary marker of r bits and charge a distinct position of any superstring
to every m-block word containing that marker. The upper bound uses the classical
universal binary word theorem of de Bruijn. Here it is proved using a primitive
element of the field with two to the k elements and a nonzero coordinate functional.
https://oeis.org/A175808 · https://github.com/lefttosolve2/open-math-agents/pull/55146 -/

namespace Chen

theorem marker_bound {α : Type*} [Fintype α] [DecidableEq α]
    (marker : α) (r k L : ℕ) (_hr : 0 < r)
    (read : ℕ → α) (start : (Fin k → α) → ℕ)
    (fit : ∀ v, start v + r*k < L)
    (first : ∀ v, read (start v) = marker)
    (tail : ∀ v (j : Fin k), read (start v + r*(j.val+1)) = v j) :
    Fintype.card α ^ (k+1) - (Fintype.card α - 1) ^ (k+1) ≤ L := by
  classical
  let W := {x : Fin (k+1) → α // ¬ ∀ i, x i ≠ marker}
  let hits (x : W) := Finset.univ.filter (fun i => x.val i = marker)
  have nonempty (x : W) : (hits x).Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp x.property
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_not.mp hi⟩⟩
  let pos (x : W) := (hits x).min' (nonempty x)
  have atPos (x : W) : x.val (pos x) = marker :=
    (Finset.mem_filter.mp (show pos x ∈ hits x from Finset.min'_mem _ _)).2
  let drop (x : W) (j : Fin k) := x.val ((pos x).succAbove j)
  have before (x : W) (j : Fin k) (hj : j.val < (pos x).val) : drop x j ≠ marker := by
    intro bad
    have hp : j.castSucc < pos x := hj
    have hhit : j.castSucc ∈ hits x := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [drop,Fin.succAbove_of_castSucc_lt _ _ hp] using bad⟩
    exact (not_lt_of_ge ((hits x).min'_le _ hhit)) hp
  let charge (x : W) : Fin L :=
    ⟨start (drop x) + r*(pos x).val,lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.le_of_lt_succ (pos x).isLt)) _) (fit _)⟩
  have no_strict (x y : W) (lt : (pos x).val < (pos y).val) (eq : charge x = charge y) : False := by
    let d := (pos y).val - (pos x).val - 1
    have de : (pos y).val = (pos x).val + (d+1) := by dsimp [d]; omega
    have dl : d < (pos y).val := by omega
    let t : Fin k := ⟨d,by have := (pos y).isLt; omega⟩
    have he := congrArg Fin.val eq
    change start (drop x) + r * (pos x).val = start (drop y) + r * (pos y).val at he
    rw [de,Nat.mul_add] at he
    have starts : start (drop y) + r*(t.val+1) = start (drop x) := by change _ + r*(d+1) = _; omega
    exact before y t dl ((tail (drop y) t).symm.trans ((congrArg read starts).trans (first _)))
  have inj : Function.Injective charge := by
    intro x y eq
    have hp : pos x = pos y := Fin.ext (le_antisymm
      (by_contra fun h => no_strict y x (by omega) eq.symm)
      (by_contra fun h => no_strict x y (by omega) eq))
    have he := congrArg Fin.val eq
    change start (drop x) + r*(pos x).val = start (drop y) + r*(pos y).val at he
    rw [hp] at he
    have se := Nat.add_right_cancel he
    have dEq (j : Fin k) : drop x j = drop y j := by rw [←tail (drop x) j,←tail (drop y) j,se]
    apply Subtype.ext
    funext i
    by_cases mark : i = pos x
    · rw [mark,atPos,hp,atPos]
    · obtain ⟨t,et⟩ := Fin.exists_succAbove_eq mark
      have q := dEq t
      change x.val ((pos x).succAbove t) = y.val ((pos y).succAbove t) at q
      rw [←hp,et] at q
      exact q
  let E : {w : Fin (k+1) → α // ∀ i, w i ≠ marker} ≃ (Fin (k+1) → {a : α // a ≠ marker}) :=
    {toFun w i := ⟨w.val i,w.property i⟩
     invFun w := ⟨fun i => (w i).val, fun i => (w i).property⟩
     left_inv _ := rfl
     right_inv _ := rfl}
  have hα : Fintype.card {a : α // a ≠ marker} = Fintype.card α - 1 := by
    simp
  have size : Fintype.card W = Fintype.card α ^ (k+1) - (Fintype.card α-1) ^ (k+1) := by
    rw [show Fintype.card W = _ from Fintype.card_subtype_compl (fun x : Fin (k+1) → α => ∀ i, x i ≠ marker),
      Fintype.card_congr E]
    simp [hα]
  simpa [size] using Fintype.card_le_of_injective charge inj

end Chen

namespace Chen

private def unpack {r : ℕ} (x : List (Fin r → Bool)) : List Bool := x.flatMap List.ofFn

private theorem unpack_length {r : ℕ} (x : List (Fin r → Bool)) :
    (unpack x).length = r*x.length := by
  induction x with
  | nil => simp [unpack]
  | cons h t ih => simp [unpack,List.length_append,Nat.mul_succ] at *; omega

private def blockRead (s : List Bool) (r p : ℕ) : Fin r → Bool :=
  fun b => s.getD (p+b.val) false

private theorem read_start {r : ℕ} (pre post : List Bool) (a : Fin r → Bool) :
    blockRead (pre ++ List.ofFn a ++ post) r pre.length = a := by
  funext b
  have le : pre.length ≤ pre.length + b.val := by omega
  have lt : b.val < (List.ofFn a).length := by simp
  simp only [blockRead,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right le, Nat.add_sub_cancel_left,List.getElem?_append_left lt,
    List.getElem?_eq_getElem lt,List.getElem_ofFn,Option.getD_some]

private theorem read_inside {r : ℕ} (xs : List (Fin r → Bool)) (pre post : List Bool)
    (i : ℕ) (hi : i < xs.length) :
    blockRead (pre ++ unpack xs ++ post) r (pre.length + r*i) = xs[i] := by
  induction xs generalizing pre i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simpa [unpack,List.append_assoc] using read_start pre (unpack xs ++ post) a
    | succ i =>
      have prior := ih (pre++List.ofFn a) i (by simpa using hi)
      simpa [unpack,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using prior

private def digitsBE (bs : List Bool) : List ℕ := bs.map Bool.toNat

private def evalBits (bs : List Bool) : ℕ := Nat.ofDigits 2 (digitsBE bs).reverse

private theorem digit_bound (bs : List Bool) : ∀ x ∈ (digitsBE bs).reverse, x < 2 := by
  intro v h
  obtain ⟨b,-,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  cases b <;> decide

private theorem eval_bound (bs : List Bool) : evalBits bs < 2^bs.length := by
  simpa [evalBits,digitsBE] using Nat.ofDigits_lt_base_pow_length (by decide : 1<2) (digit_bound bs)

private theorem bin_of_true (bs : List Bool) : OMA.S_oeis_a175808.bin (evalBits (true :: bs)) = true :: bs := by
  have digits := Nat.digits_ofDigits 2 (by decide) (digitsBE (true::bs)).reverse (digit_bound _) (by
    intro nn; simp [digitsBE])
  simp only [OMA.S_oeis_a175808.bin,evalBits,digits,List.reverse_reverse]
  simp [digitsBE,List.map_map,Function.comp_def]

private theorem eval_append (a b : List Bool) :
    evalBits (a++b)=evalBits b + 2^b.length * evalBits a := by
  simp [evalBits,digitsBE,Nat.ofDigits_append]

private theorem marker_word {s : ℕ} :
    List.ofFn (fun b : Fin (s+1) => decide (b.val=0)) = true :: List.replicate s false := by
  rw [List.ofFn_succ]
  simp [List.ofFn_const]

private theorem eval_marker (s : ℕ) : evalBits (true :: List.replicate s false) = 2^s := by
  simp [evalBits,digitsBE,Nat.ofDigits_append]

private theorem covered (n : ℕ) :
    ∃ s : List Bool, s.length = OMA.S_oeis_a175808.a n ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ n → OMA.S_oeis_a175808.bin m <:+: s := by
  let l := ((List.range (n+1)).map OMA.S_oeis_a175808.bin).flatten
  let T : Set ℕ := {L | ∃ s : List Bool, s.length = L ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ n → OMA.S_oeis_a175808.bin m <:+: s}
  change sInf T ∈ T
  apply Nat.sInf_mem
  refine ⟨l.length,l,rfl,?_⟩
  intro m hm hmn
  apply List.infix_of_mem_flatten
  exact List.mem_map.mpr ⟨m,List.mem_range.mpr (by omega),rfl⟩

theorem lower (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    (2^r)^m - (2^r-1)^m ≤ OMA.S_oeis_a175808.a ((2^r)^m/2 + (2^r)^(m-1) - 1) := by
  cases r with
  | zero => omega
  | succ s =>
    cases m with
    | zero => omega
    | succ k =>
      classical
      let q := 2^(s+1)
      let N := q^(k+1)/2+q^k-1
      change q^(k+1)-(q-1)^(k+1) ≤ OMA.S_oeis_a175808.a N
      let M : Fin (s+1) → Bool := fun b => decide (b.val=0)
      let w (v : Fin k → Fin (s+1) → Bool) := List.ofFn M ++ unpack (List.ofFn v)
      have head : List.ofFn M = true :: List.replicate s false := marker_word
      have wn (v : Fin k → Fin (s+1) → Bool) : OMA.S_oeis_a175808.bin (evalBits (w v)) = w v := by
        simpa only [w,head,List.cons_append] using bin_of_true (List.replicate s false ++ unpack (List.ofFn v))
      have half : q^(k+1)/2 = q^k*2^s := by
        calc q^(k+1)/2 = (q^k*(2^s*2))/2 := by rw [pow_succ q]; rfl
             _ = _ := by rw [←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2)]
      have worth (v : Fin k → Fin (s+1) → Bool) : 1 ≤ evalBits (w v) ∧ evalBits (w v) ≤ N := by
        let t := unpack (List.ofFn v)
        have tl : t.length = (s+1)*k := by simp [t,unpack_length]
        have tp : 2^t.length = q^k := by rw [tl,pow_mul]
        have e : evalBits (w v) = evalBits t + q^k*2^s := by
          change evalBits (List.ofFn M ++ t) = _
          rw [eval_append,head,eval_marker,tp]
        have lb := eval_bound t
        rw [tp] at lb
        have basepos : 0 < q^k*2^s := by dsimp [q]; positivity
        dsimp [N]
        rw [half,e]
        omega
      obtain ⟨word,len,cover⟩ := covered N
      have occurs (v : Fin k → Fin (s+1) → Bool) : w v <:+: word := by
        simpa only [wn] using cover _ (worth v).1 (worth v).2
      choose pre post eq using occurs
      let start (v : Fin k → Fin (s+1) → Bool) := (pre v).length
      have fit (v) : start v + (s+1)*k < word.length := by
        rw [←eq v]
        simp [w,start,unpack_length]
        omega
      have first (v) : blockRead word (s+1) (start v) = M := by
        rw [←eq v]
        simpa [w,start,List.append_assoc] using
          read_start (pre v) (unpack (List.ofFn v) ++ post v) M
      have tail (v) (j : Fin k) : blockRead word (s+1) (start v + (s+1)*(j.val+1)) = v j := by
        rw [←eq v]
        have block := read_inside (List.ofFn v) (pre v ++ List.ofFn M) (post v) j.val (by simp)
        simpa [w,start,Nat.mul_succ,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using block
      have main := marker_bound M (s+1) k word.length (by omega) (blockRead word (s+1)) start fit first tail
      simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,len,q] using main

end Chen

namespace Chen
open Filter OMA.S_oeis_a175808

theorem frequent_of_finite_bound
    (lower : ∀ r m : ℕ, 0 < r → 0 < m →
      (2^r)^m - (2^r - 1)^m ≤ a ((2^r)^m/2+(2^r)^(m-1)-1))
    (ε : ℝ) (hε : 0<ε) : ∃ᶠ n : ℕ in atTop, (2-ε)*n ≤ (a n : ℝ) := by
  by_cases he : ε ≤ 2
  · obtain ⟨r,hr⟩ := exists_nat_gt (8/ε)
    let q : ℕ := 2^r
    have rq : r<q := Nat.lt_two_pow_self
    have hr0 : 0<r := by
      have : 0<(r:ℝ) := lt_trans (by positivity) hr
      exact_mod_cast this
    have hq : 2 ≤ q := Nat.le_pow hr0
    have hQr : (r:ℝ)<q := by exact_mod_cast rq
    have hQ : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0:ℝ)<q := by linarith
    have hbudget : 8 ≤ ε*q := by
      have h := (div_lt_iff₀ hε).mp (hr.trans hQr)
      linarith
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := ((q:ℝ)-1)/q) (div_nonneg (by linarith) hq0.le)
      ((div_lt_one hq0).mpr (by linarith))
    obtain ⟨K,hK⟩ := eventually_atTop.mp (decay.eventually_lt_const (show (0:ℝ)<ε/4 by positivity))
    apply frequently_atTop.mpr
    intro N
    let k := max N K
    let t := q^(k+1)/2 + q^k - 1
    have qhuge : k < q^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq k)
    have hp : 2≤q^(k+1) := hq.trans (Nat.le_pow (by omega))
    refine ⟨t,?_ ,?_⟩
    · dsimp [t]
      have : N ≤ k := le_max_left ..
      omega
    · have hfinite : q^(k+1)-(q-1)^(k+1) ≤ a t := by
        simpa only [Nat.add_one_sub_one, q,t] using lower r (k+1) hr0 (by omega)
      have hsub : (q-1)^(k+1) ≤ q^(k+1) := Nat.pow_le_pow_left (Nat.sub_le ..) _
      have hl : (q:ℝ)^(k+1)-((q:ℝ)-1)^(k+1) ≤ a t := by
        have h : ((q^(k+1)-(q-1)^(k+1):ℕ):ℝ) ≤ (a t:ℝ) := by exact_mod_cast hfinite
        simpa only [Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_sub (show 1≤q by omega), Nat.cast_one] using h
      have htc : (t:ℝ) ≤ (q:ℝ)^(k+1)/2 + (q:ℝ)^k := by
        calc
          (t:ℝ) ≤ ((q^(k+1)/2+q^k : ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ 1
          _ ≤ _ := by push_cast; exact add_le_add_left (by exact_mod_cast (Nat.cast_div_le (m:=q^(k+1)) (n:=2) (α:=ℝ))) _
      have hks : K ≤ k+1 := (le_max_right .. : K≤k).trans (by omega)
      have hh := hK (k+1) hks
      change (((q:ℝ)-1)/q)^(k+1)<ε/4 at hh
      rw [div_pow] at hh
      have herr := (div_lt_iff₀ (pow_pos hq0 (k+1))).mp hh
      have hm := mul_le_mul_of_nonneg_right hbudget (show 0≤(q:ℝ)^k by positivity)
      have hlarge := mul_le_mul_of_nonneg_left htc (show 0≤2-ε by linarith)
      simp only [pow_succ] at hlarge hl herr
      nlinarith [mul_nonneg hε.le (show 0≤(q:ℝ)^k by positivity)]
  · apply Filter.Eventually.frequently
    filter_upwards with n
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
end Chen

open Filter OMA.S_oeis_a175808
namespace ChenUpper

/-- A linearized binary de Bruijn cycle of order k. -/
def UniversalWords : Prop := ∀ k : ℕ, 0 < k →
  ∃ s : List Bool, s.length ≤ 2 ^ k + (k-1) ∧
    ∀ w : List Bool, w.length = k → w <:+: s

theorem finite_upper (h : UniversalWords) (n : ℕ) (hn : 0 < n) :
    a n ≤ 2*n + Nat.log 2 n := by
  let j := Nat.log 2 n
  obtain ⟨s, hlen, hfull⟩ := h (j+1) (by omega)
  have fit (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : bin m <:+: s := by
    have hs : (bin m).length ≤ j+1 := by
      simpa [bin, Nat.length_digits 2 m (by decide) (by omega), j] using
        Nat.succ_le_succ (Nat.log_mono_right (b := 2) hmn)
    let pad := List.replicate (j+1-(bin m).length) false
    have hc : ((bin m) ++ pad).length = j+1 := by simp [pad]; omega
    exact (List.prefix_append (bin m) pad).isInfix.trans (hfull _ hc)
  have hmin : a n ≤ s.length := Nat.sInf_le ⟨s,rfl,fit⟩
  have hj : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn.ne'
  simpa [pow_succ] using hmin.trans (hlen.trans (by dsimp; omega : 2^(j+1)+(j+1-1) ≤ 2*n+j))

theorem eventually_upper (h : UniversalWords) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (2+ε)*n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds he))
  filter_upwards [eventually_ge_atTop (2^K : ℕ)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  let j := Nat.log 2 n
  have hKj : K ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hj : (j:ℝ) ≤ ε*(2:ℝ)^j := by
    have hv := hK j hKj
    simp only [pow_one] at hv
    exact le_of_lt ((div_lt_iff₀ (by positivity)).mp hv)
  have hpow : (2:ℝ)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hb : (a n:ℝ) ≤ 2*n+j := by exact_mod_cast finite_upper h n hp
  nlinarith [mul_le_mul_of_nonneg_left hpow he.le]

end ChenUpper

open IntermediateField
namespace ChenUpper

private theorem windows (k : ℕ) (hk : 0 < k) :
    ∃ f : ℕ → Bool, (∀ i < k-1, f i = false) ∧
      ∀ w : Fin k → Bool, (∃ i, w i = true) →
        ∃ t < 2^k-1, ∀ i : Fin k, f (t+i) = w i := by
  classical
  let F := ZMod 2
  let E := GaloisField 2 k
  let _ : Fintype E := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have powers (x : E) (hx : x ≠ 0) : ∃ t < 2^k-1, (g:E)^t = x := by
    obtain ⟨n,hn⟩ := hg (Units.mk0 x hx)
    refine ⟨n % orderOf g, ?_, ?_⟩
    · have hb := orderOf_le_card (x := g)
      rw [Nat.card_units, GaloisField.card 2 k hk.ne'] at hb
      exact (Nat.mod_lt _ (orderOf_pos g)).trans_le hb
    · exact congrArg (fun u : Eˣ => (u:E)) ((pow_mod_orderOf g n).trans hn)
  have full : F⟮(g:E)⟯ = ⊤ := by
    apply top_unique
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    obtain ⟨t,_,ht⟩ := powers x hx
    exact ht ▸ pow_mem (mem_adjoin_simple_self F (g:E)) t
  let pb := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) (g:E))).map
    ((IntermediateField.equivOfEq full).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (g:E) := rfl
  have hd : pb.dim = k := pb.finrank.symm.trans (GaloisField.finrank 2 hk.ne')
  let idx : Fin pb.dim := ⟨0, by omega⟩
  let L := pb.basis.coord idx
  have zone : L (pb.basis idx) = 1 := by
    change (pb.basis.repr (pb.basis idx)) idx = 1
    rw [Module.Basis.repr_self]; simp
  let code (x:E) (i:Fin k) : F := L (x * (g:E)^(i:ℕ))
  have inj : Function.Injective code := by
    intro x y h
    by_contra hne
    have hh : L.comp (LinearMap.mulLeft F x) = L.comp (LinearMap.mulLeft F y) := by
      apply pb.basis.ext
      intro i
      simpa only [code, Fin.val_cast, LinearMap.comp_apply, LinearMap.mulLeft_apply, pb.basis_eq_pow, hgen] using
        congrFun h (i.cast hd)
    have heq := LinearMap.congr_fun hh ((x-y)⁻¹ * pb.basis idx)
    change L (x * _) = L (y * _) at heq
    have hzero : L ((x-y)*((x-y)⁻¹ * pb.basis idx)) = 0 := by
      rw [sub_mul,map_sub,heq,sub_self]
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul,zone] at hzero
    exact one_ne_zero hzero
  have card : Fintype.card E = Fintype.card (Fin k → F) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk.ne']
    simp [F,ZMod.card]
  have onto := ((Fintype.bijective_iff_injective_and_card code).2 ⟨inj,card⟩).2
  let bits (w : Fin k → Bool) (i:Fin k) : F := if w i then 1 else 0
  let seed : Fin k → Bool := fun i => decide (i.val = k-1)
  obtain ⟨z,hz⟩ := onto (bits seed)
  have nonzero (w : Fin k → Bool) (x:E) (e : code x = bits w) (h : ∃ i,w i=true) : x ≠ 0 := by
    rintro rfl
    obtain ⟨i,hi⟩ := h
    have he := congrFun e i
    simp [code,bits,hi] at he
  have nz : z ≠ 0 := nonzero seed z hz ⟨⟨k-1,by omega⟩, by simp [seed]⟩
  let f (i:ℕ) := decide (L (z*(g:E)^i) = 1)
  refine ⟨f,?_,?_⟩
  · intro i hi
    have he := congrFun hz (⟨i,by omega⟩ : Fin k)
    change L (z*(g:E)^i) = _ at he
    simp [f,he,bits,seed,show i ≠ k-1 by omega]
  · intro w hw
    obtain ⟨x,hx⟩ := onto (bits w)
    obtain ⟨t,ht,he⟩ := powers (x/z) (div_ne_zero (nonzero w x hx hw) nz)
    refine ⟨t,ht,fun i => ?_⟩
    have hw' := congrFun hx i
    have hmul : z*(g:E)^t=x := by rw [he,mul_comm,div_mul_cancel₀ x nz]
    change L (x*(g:E)^(i:ℕ)) = _ at hw'
    simp only [f,pow_add,← mul_assoc,hmul,hw',bits]
    cases w i <;> simp

theorem universal_words : UniversalWords := by
  intro k hk
  obtain ⟨f,hstart,hcover⟩ := windows k hk
  let word := false :: (List.range (2^k+k-2)).map f
  refine ⟨word,?_,?_⟩
  · simp [word]; have := Nat.two_pow_pos k; omega
  intro w hw
  by_cases hb : ∃ i : Fin k, w[i.val]'(by omega) = true
  · obtain ⟨t,ht,he⟩ := hcover (fun i => w[i.val]'(by omega)) hb
    apply List.infix_iff_getElem?.2
    refine ⟨t+1,by simp [word]; omega,?_⟩
    intro i hi
    rw [List.getElem?_eq_getElem (by simp [word]; omega)]
    simpa [word,show i+(t+1)=(t+i)+1 by omega] using he ⟨i,by omega⟩
  · apply List.infix_iff_getElem?.2
    refine ⟨0,by simp [word]; have := Nat.two_pow_pos k; omega,?_⟩
    intro i hi
    have hfalse : w[i] = false := by
      have hn := fun (e : w[i] = true) => hb ⟨⟨i,by omega⟩,e⟩
      cases e : w[i] <;> simp_all
    rw [hfalse, List.getElem?_eq_getElem (by simp [word]; have := Nat.two_pow_pos k; omega)]
    cases i with
    | zero => rfl
    | succ i => simp [word,hstart i (by omega)]
end ChenUpper

theorem OMA.solution : type_of% @OMA.S_oeis_a175808.main := by
  intro ε he
  exact ⟨ChenUpper.eventually_upper ChenUpper.universal_words ε he,
    Chen.frequent_of_finite_bound Chen.lower ε he⟩
